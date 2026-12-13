import ImportedProofs.Secp256k1Decompress.ARM64.Baseline

open Crypto.Baseline.Stateless (Equal)
open ARM64.crypto_secp256k1_decompress (requirements)

example : Equal requirements := ARM64.crypto_secp256k1_decompress.equal

#print axioms ARM64.crypto_secp256k1_decompress.equal
