import ImportedProofs.Secp256k1Verify.RISCV64.Admission
import ImportedProofs.Secp256k1Verify.Scalar

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.P256.ModPow (encodeMont)

structure CurveConstants (s : CPU) : Prop where
  orderValue : (readLimbs s.mem (s.pc + BitVec.ofNat 64 orderRecordOffset)).value = order
  orderInverse : s.mem.read64 (s.pc + BitVec.ofNat 64 (orderRecordOffset + 32)) =
    BitVec.ofNat 64 montgomeryWord
  orderOne : (readLimbs s.mem (s.pc + BitVec.ofNat 64 (orderRecordOffset + 40))).value =
    encodeMont order 1
  orderR2 : (readLimbs s.mem (s.pc + BitVec.ofNat 64 (orderRecordOffset + 72))).value =
    montgomeryR2
  orderExponent : (readLimbs s.mem (s.pc + BitVec.ofNat 64 inverseExponentOffset)).value = order - 2
  halfOrderValue : (readLimbs s.mem (s.pc + BitVec.ofNat 64 halfOrderOffset)).value = halfOrder
  gx : (readLimbs s.mem (s.pc + BitVec.ofNat 64 generatorOffset)).value =
    0x9981e643e9089f48979f48c033fd129c231e295329bc66dbd7362e5a487e2097
  gy : (readLimbs s.mem (s.pc + BitVec.ofNat 64 (generatorOffset + 32))).value =
    0xcf3f851fd4a582d670b6b59aac19c1368dfc5d5d1f1dc64db15ea6d2d3dbabe2
  fieldOne : (readLimbs s.mem (s.pc + BitVec.ofNat 64 fieldOneOffset)).value =
    encodeMont Secp256k1LiftX.prime 1

  b3 : (readLimbs s.mem (s.pc + 0x18c8#64)).value = 0x1500005025
  affineExponent : (readLimbs s.mem (s.pc + 0x1908#64)).value = Secp256k1PointAffine.inverseExponent
  fieldModulus : (readLimbs s.mem (s.pc + 0x17b8#64)).value = Secp256k1LiftX.prime
  fieldInverse : s.mem.read64 (s.pc + 0x17d8#64) = 0xd838091dd2253531#64
  fieldRadixSquare : (readLimbs s.mem (s.pc + 0x1800#64)).value = 0x1000007a2000e90a1

end Discv5.Imported.Secp256k1Verify.RISCV64
