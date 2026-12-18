import ImportedProofs.Secp256k1ECDH.ARM64.Layout

namespace Discv5.Imported.Secp256k1ECDH.ARM64

open Arm64 (State)
open Crypto.ARM64.Linked (Word)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Secp256k1PointMul.ARM64 (b3 modulus)
open Secp256k1PointDouble (prime)

set_option maxRecDepth 15000
set_option maxHeartbeats 3500000

theorem multiply_tables {s : State} (h : Entry s)
    (triple : (readLimbs s.mem (s.pc + 0x1a48#64)).value = 0x1500005025) : MulPool s := by
  have field : (modulus (mulBase s.pc)).base = s.pc + 0x1938#64 := by
    unfold modulus mulBase
    rw [BitVec.add_assoc]; rfl
  have curve : (b3 (mulBase s.pc)).base = s.pc + 0x1a48#64 := by
    unfold b3 Secp256k1PointAdd.ARM64.b3 Secp256k1PointMul.ARM64.addBase mulBase
    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  apply h.mulPool
  constructor
  · rw [field]
    have stored := h.modulus
    change (readLimbs s.mem (s.pc + 0xa10#64 + 0xf28#64)).value = _ at stored
    rw [BitVec.add_assoc] at stored
    exact stored
  · rw [field, BitVec.add_assoc]
    have stored := h.inverse
    change s.mem.read64 (s.pc + 0xa10#64 + 0xf48#64) = _ at stored
    rw [BitVec.add_assoc] at stored
    exact stored
  · rw [field, BitVec.add_assoc]
    have stored := h.one
    change (readLimbs s.mem (s.pc + 0xa10#64 + 0xf50#64)).value = _ at stored
    rw [BitVec.add_assoc] at stored
    exact stored.trans (by decide +kernel)
  · rw [curve]; exact triple

end Discv5.Imported.Secp256k1ECDH.ARM64
