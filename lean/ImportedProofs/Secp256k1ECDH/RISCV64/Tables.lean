import ImportedProofs.Secp256k1ECDH.RISCV64.Layout

namespace Discv5.Imported.Secp256k1ECDH.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Secp256k1PointMul.RISCV64 (b3 modulus)
open Secp256k1PointDouble (prime)

set_option maxRecDepth 15000
set_option maxHeartbeats 3500000

theorem multiply_tables {s : CPU} (h : Entry s) (table : LiftTable s)
    (triple : (readLimbs s.mem (s.pc + 0x2868#64)).value = 0x1500005025) : MulPool s := by
  have field : (modulus (mulBase s.pc)).base = s.pc + 0x2758#64 := by
    unfold modulus mulBase
    rw [BitVec.add_assoc]; rfl
  have curve : (b3 (mulBase s.pc)).base = s.pc + 0x2868#64 := by
    unfold b3 Secp256k1PointAdd.RISCV64.b3 Secp256k1PointMul.RISCV64.addBase mulBase
    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  apply h.mulPool
  constructor
  · rw [field]; exact table.modulus
  · rw [field, BitVec.add_assoc]; exact table.inverse
  · rw [field, BitVec.add_assoc]; exact table.one
  · rw [curve]; exact triple

end Discv5.Imported.Secp256k1ECDH.RISCV64
