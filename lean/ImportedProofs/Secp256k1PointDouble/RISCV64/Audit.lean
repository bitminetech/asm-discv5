import ImportedProofs.Secp256k1PointDouble.RISCV64.Equal

open Crypto.Baseline.Stateless (Equal)

example : Equal Discv5.Imported.Secp256k1PointDouble.RISCV64.specification.requirements :=
  RISCV64.crypto_secp256k1_point_double.equal

example : Equal (Crypto.P256.ModAdd.RISCV64.sailTransfer 104).specification.requirements :=
  Crypto.Secp256k1.ModAdd.RISCV64.secp256k1_mod_add.equal

example : Equal (Crypto.P256.ModSub.RISCV64.sailTransfer 104).specification.requirements :=
  Crypto.Secp256k1.ModSub.RISCV64.secp256k1_mod_sub.equal

example : Equal (Crypto.P256.ModMul.RISCV64.sailTransferFor true).specification.requirements :=
  Crypto.P256.ModMul.RISCV64.p256_mod_mul.equal

#print axioms RISCV64.crypto_secp256k1_point_double.equal
#print axioms Crypto.Secp256k1.ModAdd.RISCV64.secp256k1_mod_add.equal
#print axioms Crypto.Secp256k1.ModSub.RISCV64.secp256k1_mod_sub.equal
#print axioms Crypto.P256.ModMul.RISCV64.p256_mod_mul.equal
