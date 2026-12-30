# A field of TLS 1.2 with two names

**Clause**: RFC 5246, August 2008, §A.4.3, beside §7.4.7.2.

**What the text says.** The client's Diffie-Hellman public value is `opaque dh_Yc<1..2^16-1>;` in §7.4.7.2, with an explanation of `dh_Yc` below. Appendix A has the structures of all sections once more, and in §A.4.3 the same field of the same structure has another name:

```
struct {
    select (PublicValueEncoding) {
        case implicit: struct {};
        case explicit: opaque DH_Yc<1..2^16-1>;
    } dh_public;
} ClientDiffieHellmanPublic;
```

**The problem.** One field has two names. The other values of this key exchange, `dh_p`, `dh_g` and `dh_Ys`, are written the same in §7.4.3 and §A.4.2. §A.4.3 should have `dh_Yc`.

**What the transcription does.** It has the name of §7.4.7.2, `dh_Yc` of `Net.Tls12.ClientDiffieHellmanPublic`. The structure in §A.4.3 is a copy of it for the generator, in which this one name is another one (`COPIES` in `net-gen`). Everything else in the two has to be the same, or the text is refused, and the Lean says how the copy calls the field. Nothing is corrected.

**What the implementations do.** No byte of a message depends on the name, so none is read or written in another way.

**Known elsewhere.** The RFC Editor has 22 errata for RFC 5246, as of Feb 12 2026, and none is about this place. We report nothing ourselves (spec 002 FR8).
