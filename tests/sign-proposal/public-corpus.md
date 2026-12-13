# Public signing corpus

The fixture contains all 161 kind 9 signing records from
`secp256k1-generated.bin` and `devp2p.bin`, in generator order. It contains
public generated keys and published protocol vectors. The real harness
also checks four invalid keys with a sentinel output buffer. The retry
and exhaustion harnesses use the existing isolated HMAC test doubles.

Generate the input files with `tests/generator/primitives.py` at
asm-crypto revision `6df4597fa0c3584d5eef4f89cbc647797316853d`.
Its runner specifies libsecp256k1 revision
`6e2c8bc4ecdc6e71dbe7a368f360d8d453ce435d` and verifies the hashes
of its published input sources.

| File | SHA-256 |
| --- | --- |
| `secp256k1-generated.bin` | `3ca0cca9a545721678ede335fb7228960c406827283faa753bbdcb4946553228` |
| `devp2p.bin` | `59fe1513e63b26fa43b3205babbb5f1fb66843502385aca55d07fc6e74bea8ac` |
| `public-corpus.bin` | `34cb7eeb46c9b68b757eca792df13bd11286341a36eef2a2866f93b37e0fe136` |

Keep the kind, label, and body of each signing record unchanged.

```sh
python3 -I tests/sign-proposal/public-vectors.py \
  --pack-corpus tests/sign-proposal/public-corpus.bin \
  --corpus <vector-directory>/secp256k1-generated.bin \
  --corpus <vector-directory>/devp2p.bin
```
