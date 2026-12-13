import ImportedProofs.Secp256k1PointDouble.X86_64.Equal
import Proofs.P256ModMul.X86Equal

example : Crypto.Baseline.Stateless.Equal
    Discv5.Imported.Secp256k1PointDouble.X86_64.specification.requirements :=
  X86_64.crypto_secp256k1_point_double.equal

example : Crypto.Baseline.Stateless.Equal (Crypto.P256.ModAdd.X86_64.specification 104).requirements :=
  Crypto.Secp256k1.ModAdd.X86_64.secp256k1_mod_add.equal

example : Crypto.Baseline.Stateless.Equal (Crypto.P256.ModSub.X86_64.specification 104).requirements :=
  Crypto.Secp256k1.ModSub.X86_64.secp256k1_mod_sub.equal

example : Crypto.Baseline.Stateless.Equal (Crypto.P256.ModMul.X86_64.specificationFor true).requirements :=
  Crypto.P256.ModMul.X86_64.p256_mod_mul.equal

#print axioms X86_64.crypto_secp256k1_point_double.equal
#print axioms Crypto.Secp256k1.ModAdd.X86_64.secp256k1_mod_add.equal
#print axioms Crypto.Secp256k1.ModSub.X86_64.secp256k1_mod_sub.equal
#print axioms Crypto.P256.ModMul.X86_64.p256_mod_mul.equal
