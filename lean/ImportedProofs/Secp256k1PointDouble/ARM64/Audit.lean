import ImportedProofs.Secp256k1PointDouble.ARM64.Equal


example : Crypto.Baseline.Stateless.Equal Discv5.Imported.Secp256k1PointDouble.ARM64.specification.requirements :=
  ARM64.crypto_secp256k1_point_double.equal

example : Crypto.Baseline.Stateless.Equal (Crypto.P256.ModAdd.ARM64.specification 104).requirements :=
  Crypto.Secp256k1.ModAdd.ARM64.secp256k1_mod_add.equal

example : Crypto.Baseline.Stateless.Equal (Crypto.P256.ModSub.ARM64.specification 104).requirements :=
  Crypto.Secp256k1.ModSub.ARM64.secp256k1_mod_sub.equal

example : Crypto.Baseline.Stateless.Equal (Crypto.P256.ModMul.ARM64.specificationFor true).requirements :=
  Crypto.P256.ModMul.ARM64.p256_mod_mul.equal

#print axioms ARM64.crypto_secp256k1_point_double.equal
#print axioms Crypto.Secp256k1.ModAdd.ARM64.secp256k1_mod_add.equal
#print axioms Crypto.Secp256k1.ModSub.ARM64.secp256k1_mod_sub.equal
#print axioms Crypto.P256.ModMul.ARM64.p256_mod_mul.equal
