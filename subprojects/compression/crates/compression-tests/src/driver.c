/* What the reference implementations of the formats say (spec 062 FR5): a line with a string of JSON for each line with one, neither of which
   needs an escape. It is compiled with their sources by `driver.rs`, for each of them alone: XXHASH or ZLIB says which.

   Bytes are hexadecimal digits, and `-` stands for none. */

#define _GNU_SOURCE
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

/* What is between the words of a question. */
#define BETWEEN " \"\n"

typedef struct {
  uint8_t* bytes;
  size_t size;
} Bytes;

static void fail(const char* why) {
  fprintf(stderr, "driver.c: %s\n", why);
  exit(2);
}

static void* memory(size_t size) {
  void* found = malloc(size ? size : 1);
  if (!found) fail("no memory");
  return found;
}

static int digit(char c) {
  if (c >= '0' && c <= '9') return c - '0';
  if (c >= 'a' && c <= 'f') return c - 'a' + 10;
  fail("no hexadecimal digit");
  return 0;
}

static char* word(void) {
  char* found = strtok(NULL, BETWEEN);
  if (!found) fail("a word is missing");
  return found;
}

/* The bytes of the next word, in memory of exactly their size. */
static Bytes bytes(void) {
  char* digits = word();
  Bytes found = {0, 0};
  size_t i;
  if (strcmp(digits, "-") != 0) found.size = strlen(digits) / 2;
  found.bytes = memory(found.size);
  for (i = 0; i < found.size; i++) found.bytes[i] = (uint8_t)(digit(digits[2 * i]) * 16 + digit(digits[2 * i + 1]));
  return found;
}

static void show(const uint8_t* from, size_t size) {
  static const char DIGITS[] = "0123456789abcdef";
  size_t i;
  if (!size) putchar('-');
  for (i = 0; i < size; i++) {
    putchar(DIGITS[from[i] >> 4]);
    putchar(DIGITS[from[i] & 15]);
  }
}

#if defined(XXHASH)

#define XXH_STATIC_LINKING_ONLY
#define XXH_IMPLEMENTATION
#include "xxhash.h"

/* `<name> seed|secret|both <seed> <secret> <data>`: the digest, by one call and by pieces, which have to be the same. */
static void answer(char* name) {
  char* key = word();
  uint64_t seed = strtoull(word(), NULL, 10);
  Bytes secret = bytes(), data = bytes();
  const void* d = data.size ? data.bytes : NULL;
  size_t half = data.size / 2 + (data.size > 3), rest = data.size - half;
  if (!strcmp(name, "xxh32")) {
    XXH32_state_t state;
    XXH32_hash_t whole = XXH32(d, data.size, (XXH32_hash_t)seed);
    XXH32_reset(&state, (XXH32_hash_t)seed);
    XXH32_update(&state, data.bytes, half);
    XXH32_update(&state, data.bytes + half, rest);
    if (XXH32_digest(&state) != whole) fail("two digests of xxh32");
    printf("%08x", whole);
  } else if (!strcmp(name, "xxh64")) {
    XXH64_state_t state;
    XXH64_hash_t whole = XXH64(d, data.size, seed);
    XXH64_reset(&state, seed);
    XXH64_update(&state, data.bytes, half);
    XXH64_update(&state, data.bytes + half, rest);
    if (XXH64_digest(&state) != whole) fail("two digests of xxh64");
    printf("%016llx", (unsigned long long)whole);
  } else {
    int is_wide = !strcmp(name, "xxh128");
    XXH3_state_t* state = XXH3_createState();
    XXH128_hash_t whole = {0, 0}, pieces;
    if (!is_wide && strcmp(name, "xxh3")) fail("no such digest");
    if (!strcmp(key, "seed")) {
      if (is_wide) whole = XXH3_128bits_withSeed(d, data.size, seed);
      else whole.low64 = XXH3_64bits_withSeed(d, data.size, seed);
      if (is_wide) XXH3_128bits_reset_withSeed(state, seed);
      else XXH3_64bits_reset_withSeed(state, seed);
    } else if (!strcmp(key, "secret")) {
      if (is_wide) whole = XXH3_128bits_withSecret(d, data.size, secret.bytes, secret.size);
      else whole.low64 = XXH3_64bits_withSecret(d, data.size, secret.bytes, secret.size);
      if (is_wide) XXH3_128bits_reset_withSecret(state, secret.bytes, secret.size);
      else XXH3_64bits_reset_withSecret(state, secret.bytes, secret.size);
    } else {
      if (is_wide) whole = XXH3_128bits_withSecretandSeed(d, data.size, secret.bytes, secret.size, seed);
      else whole.low64 = XXH3_64bits_withSecretandSeed(d, data.size, secret.bytes, secret.size, seed);
      if (is_wide) XXH3_128bits_reset_withSecretandSeed(state, secret.bytes, secret.size, seed);
      else XXH3_64bits_reset_withSecretandSeed(state, secret.bytes, secret.size, seed);
    }
    if (is_wide) {
      XXH3_128bits_update(state, data.bytes, half);
      XXH3_128bits_update(state, data.bytes + half, rest);
      pieces = XXH3_128bits_digest(state);
    } else {
      XXH3_64bits_update(state, data.bytes, half);
      XXH3_64bits_update(state, data.bytes + half, rest);
      pieces.low64 = XXH3_64bits_digest(state);
      pieces.high64 = 0;
    }
    if (!XXH128_isEqual(whole, pieces)) fail("two digests of xxh3");
    XXH3_freeState(state);
    if (is_wide) printf("%016llx", (unsigned long long)whole.high64);
    printf("%016llx", (unsigned long long)whole.low64);
  }
  free(secret.bytes);
  free(data.bytes);
}

#elif defined(ZLIB)

#include "zlib.h"

/* The four octets that a message is without (RFC 7692 §7.2.2). */
static const uint8_t TAIL[4] = {0x00, 0x00, 0xff, 0xff};

static void add(uint8_t** output, size_t* size, size_t* room, const uint8_t* from, size_t count) {
  while (*size + count > *room) *output = realloc(*output, *room = 2 * *room + count);
  if (!*output) fail("no memory");
  if (count) memcpy(*output + *size, from, count);
  *size += count;
}

/* The side that writes messages, from one question to the next, and whether it begins each of them with an empty window. */
static z_stream writer;
static int is_writing = 0, is_writer_new = 0;

/* `inflate <bits> 0|1 <past> <payload> …`: messages of one side, with a window of so many bits, whether each begins with an empty one, and what
   came before them. For each message how it ends and what comes out, up to the first that is none.
   zlib holds a stream to its window only as far as the output that it has given out before a call, so each byte of output is a call of its own.
   A block with BFINAL ends a stream for zlib, and the message goes on with one that has the same window.
   `deflate <bits> 0|1 <level> <strategy> <memory> <data> …`: the payloads that zlib writes for messages, and `deflate-more <data> …`: those of the
   messages after them. */
static void answer(char* what) {
  int number = 0;
  if (!strcmp(what, "inflate")) {
    int bits = atoi(word()), is_new = atoi(word());
    /* What came out so far, all of which is known to the next message, but for a side that forgets it. */
    Bytes before = bytes();
    size_t past_size = before.size, past_room = before.size;
    uint8_t* past = before.bytes;
    z_stream z;
    char* text;
    memset(&z, 0, sizeof z);
    if (inflateInit2(&z, -bits) != Z_OK) fail("inflateInit2");
    while ((text = strtok(NULL, BETWEEN))) {
      size_t count = strcmp(text, "-") ? strlen(text) / 2 : 0, i, start;
      uint8_t* data = memory(count + 4);
      const char* ended = "needsInput";
      for (i = 0; i < count; i++) data[i] = (uint8_t)(digit(text[2 * i]) * 16 + digit(text[2 * i + 1]));
      memcpy(data + count, TAIL, 4);
      /* What both sides forget between two messages. */
      if (is_new) past_size = 0;
      start = past_size;
      z.next_in = data;
      z.avail_in = (uInt)(count + 4);
      inflateReset(&z);
      if (past_size) {
        size_t kept = past_size < (size_t)1 << bits ? past_size : (size_t)1 << bits;
        inflateSetDictionary(&z, past + past_size - kept, (uInt)kept);
      }
      for (;;) {
        uint8_t byte;
        int result;
        z.next_out = &byte;
        z.avail_out = 1;
        /* `Z_BLOCK` stops it where a block ends, which is the only place where a message can end. */
        result = inflate(&z, Z_BLOCK);
        if (!z.avail_out) add(&past, &past_size, &past_room, &byte, 1);
        if (result == Z_DATA_ERROR) {
          ended = z.msg;
          break;
        }
        if (result == Z_STREAM_END) {
          size_t kept = past_size < (size_t)1 << bits ? past_size : (size_t)1 << bits;
          inflateReset(&z);
          if (kept) inflateSetDictionary(&z, past + past_size - kept, (uInt)kept);
          if (!z.avail_in) {
            ended = "done";
            break;
          }
          continue;
        }
        if (result != Z_OK && result != Z_BUF_ERROR) fail("inflate");
        if (z.data_type & 128) {
          /* A block has just ended, and `data_type` has how many bits are left of its last byte. It says `Z_BUF_ERROR` also when it took
             nothing but the end of the block out of bits that it had. */
          if (!z.avail_in && !(z.data_type & 7)) {
            ended = "done";
            break;
          }
        } else if (result == Z_BUF_ERROR) {
          break;
        }
      }
      if (number++) putchar('|');
      printf("%s ", ended);
      show(past + start, past_size - start);
      free(data);
      if (strcmp(ended, "done")) break;
    }
    inflateEnd(&z);
    free(past);
  } else if (!strcmp(what, "deflate") || !strcmp(what, "deflate-more")) {
    char* text;
    if (!strcmp(what, "deflate")) {
      int bits = atoi(word()), is_new = atoi(word()), level = atoi(word()), strategy = atoi(word()), space = atoi(word());
      if (is_writing) deflateEnd(&writer);
      memset(&writer, 0, sizeof writer);
      if (deflateInit2(&writer, level, Z_DEFLATED, -bits, space, strategy) != Z_OK) fail("deflateInit2");
      is_writing = 1;
      is_writer_new = is_new;
    }
    if (!is_writing) fail("no messages before these");
    while ((text = strtok(NULL, BETWEEN))) {
      size_t count = strcmp(text, "-") ? strlen(text) / 2 : 0, room = 2 * count + 1024, i, size;
      uint8_t *data = memory(count), *output = memory(room);
      for (i = 0; i < count; i++) data[i] = (uint8_t)(digit(text[2 * i]) * 16 + digit(text[2 * i + 1]));
      if (is_writer_new) deflateReset(&writer);
      writer.next_in = data;
      writer.avail_in = (uInt)count;
      writer.next_out = output;
      writer.avail_out = (uInt)room;
      if (deflate(&writer, Z_SYNC_FLUSH) != Z_OK || !writer.avail_out) {
        /* Nothing is written for a message without bytes after a flush: a block without bytes stands for it (RFC 7692 §7.2.3.6). */
        if (count) fail("deflate");
      }
      size = room - writer.avail_out;
      if (number++) putchar(' ');
      if (!size) printf("00");
      else if (size < 4 || memcmp(output + size - 4, TAIL, 4)) fail("a flush without its end");
      else show(output, size - 4);
      free(data);
      free(output);
    }
  } else {
    fail("no such question");
  }
}

#endif

int main(void) {
  char* line = NULL;
  size_t room = 0;
  while (getline(&line, &room, stdin) > 0) {
    char* first = strtok(line, BETWEEN);
    if (!first) fail("an empty line");
    putchar('"');
    answer(first);
    fputs("\"\n", stdout);
    fflush(stdout);
  }
  free(line);
  return 0;
}
