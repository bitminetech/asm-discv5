import ImportedProofs.Secp256k1ECDH.X86_64.Layout

namespace Discv5.Imported.Secp256k1ECDH.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Secp256k1PointMul.X86_64 (b3 modulus)
open Secp256k1PointDouble (prime)

set_option maxRecDepth 15000
set_option maxHeartbeats 3500000

theorem multiply_tables {s : Cpu} {a : Authority} (h : Entry s a) (alignment : s.rip.toNat % 8 = 0)
    (triple : (readLimbs s.mem (s.rip + 0x2338#64)).value = 0x1500005025) : MulPool s := by
  have field : (modulus (mulBase s.rip)).base = globalField s := by
    unfold modulus mulBase globalField
    rw [BitVec.add_assoc]; rfl
  have curve : (b3 (mulBase s.rip)).base = s.rip + 0x2338#64 := by
    unfold b3 Secp256k1PointAdd.X86_64.b3 Secp256k1PointMul.X86_64.addBase mulBase
    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  apply h.mulPool alignment
  constructor
  · rw [value_read, field]; exact h.modulus
  · rw [field]
    apply BitVec.eq_of_toNat_eq
    exact h.inverse
  · rw [value_read, field, h.one]
    decide +kernel
  · rw [value_read, curve]; exact triple

end Discv5.Imported.Secp256k1ECDH.X86_64
