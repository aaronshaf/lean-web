# The longest plaintext of AES-GCM as an AEAD

**Clause**: RFC 5116, January 2008, §5.1 and §5.2, beside NIST SP 800-38D, 5.2.1.1.

**What the text says.** §5.1 has the limits of AEAD_AES_128_GCM, which §5.2 takes over for AEAD_AES_256_GCM:

> P_MAX is 2^36 - 31 octets,

and with the tag of 16 octets

> C_MAX is 2^36 - 15 octets.

**The problem.** SP 800-38D, which the RFC takes the algorithm from, allows a plaintext of 2^39 - 256 bits at most. These are 2^36 - 32 octets, one fewer. The counter of 32 bits has no block for the last octet that the RFC allows: it begins at 2, and 2^32 - 2 blocks of 16 octets are 2^36 - 32.

**What the library does.** `Crypto.Gcm.supported` has the limit of SP 800-38D, so that `Crypto.Gcm.aead` encrypts no plaintext of 2^36 - 31 octets and decrypts no ciphertext of 2^36 - 15. The theorem `Crypto.Gcm.lengths` says so.

**What programs do.** Nobody has asked one here, for such a text has 64 GiB.

**Known elsewhere.** Erratum 5219 of the RFC Editor is about this place, and is reported, of December 28 2017. It is kept for the batch that goes out when the port is complete (spec 002 DEC-5).
