import ImportedProofs.Secp256k1ECDH.ARM64.AffineConstants

namespace Discv5.Imported.Secp256k1ECDH.ARM64

open Arm64 (State)
open Crypto.ARM64.Linked (Word)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Secp256k1PointAffine.ARM64 (WrapperEntry callImage)
open Secp256k1PointAffine (inverseExponent)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Secp256k1Decompress.ARM64 (serial_readable)

set_option maxRecDepth 16000
set_option maxHeartbeats 4500000

theorem Entry.affineAdmission {s u v t : State} {p} {events}
    (h : Entry s) (pool : MulPool s) (result : Product s u v p)
    (call : AffineCall s.pc v t)
    (path : LinkedExecution (images s.pc) s events t)
    (exponent : (readLimbs s.mem (s.pc + 0x1a88#64)).value = inverseExponent) :
    WrapperEntry t := by
  have slots := affine_stack h result call
  have data := affine_input h result call
  have constants := affine_constants h pool slots data.frame exponent
  have img : ∀ q, (callImage t).Contains q → (linked s).Contains q := by
    rw [slots.image]
    exact regionSlice_inside _ _ _ h.imageGrant.valid (by change _ ≤ 0x1ac8; decide)
  have imValid : (callImage t).Valid := by
    rw [slots.image]
    exact regionSlice_valid _ _ _ h.imageGrant.valid (by change _ ≤ 0x1ac8; decide)
  have read (p : Word) (ok : s.mem.canRead p 1 = true) := serial_readable path p 1 ok
  have write (p : Word) (ok : s.mem.canWrite p 1 = true) : t.mem.canWrite p 1 = true := by
    rw [Arm64.Memory.canWrite, allPerm_eq_of_perm path.keeps_permissions]
    exact ok
  have field := regionSlice_inside (linked s) 0x1938 72 h.imageGrant.valid (by change _ ≤ 0x1ac8; decide)
  have power := regionSlice_inside (linked s) 0x1a88 32 h.imageGrant.valid (by change _ ≤ 0x1ac8; decide)
  have st := h.substack slots.scratch (by decide)
  have pt := h.substack slots.input (by decide)
  have dst := h.substack slots.output (by decide)
  exact {
    live := call.live
    wrapper := by rw [call.pc]; exact path.keeps_code (h.code (.affine .affine))
    power := by rw [call.pc]; exact path.keeps_code (h.code (.affine .exponentiate))
    multiplier := by rw [call.pc]; exact path.keeps_code (h.code (.affine .multiply))
    codeValid := imValid
    stack := ⟨⟨h.slotValid slots.scratch (by decide),
      fun q hit => read q (h.stackGrant.toReadable.bytes q (st q hit))⟩,
      fun q hit => write q (h.stackGrant.writes q (st q hit))⟩
    point := ⟨h.slotValid slots.input (by decide),
      fun q hit => read q (h.stackGrant.toReadable.bytes q (pt q hit))⟩
    output := ⟨⟨h.slotValid slots.output (by decide),
      fun q hit => read q (h.stackGrant.toReadable.bytes q (dst q hit))⟩,
      fun q hit => write q (h.stackGrant.writes q (dst q hit))⟩
    field := by
      rw [slots.field]
      exact ⟨regionSlice_valid _ _ _ h.imageGrant.valid (by change _ ≤ 0x1ac8; decide),
        fun q hit => read q (h.imageGrant.bytes q (field q hit))⟩
    exponent := by
      rw [slots.exponent]
      exact ⟨regionSlice_valid _ _ _ h.imageGrant.valid (by change _ ≤ 0x1ac8; decide),
        fun q hit => read q (h.imageGrant.bytes q (power q hit))⟩
    stackAligned := slots.aligned
    xyAligned := h.slotAligned slots.output (by decide)
    pointAligned := h.slotAligned slots.input (by decide)
    baseAligned := by
      rw [call.pc, affineBase, BitVec.toNat_add]
      change (s.pc.toNat + 0x1370) % 2 ^ 64 % 8 = 0
      have := h.codeAlignment
      omega
    linkAligned := by
      rw [slots.continuation, BitVec.toNat_add]
      change (s.pc.toNat + 0xb0) % 2 ^ 64 % 4 = 0
      have := h.codeAlignment
      omega
    stackSize := slots.available
    stackPoint := h.separate slots.scratch slots.input (by decide) (by decide)
    stackOutput := h.separate slots.scratch slots.output (by decide) (by decide)
    stackCode := h.stackAway (h.substack slots.scratch (by decide)) img
    outputPoint := fun q both => h.separate slots.input slots.output (by decide) (by decide) q both.symm
    outputCode := h.stackAway (h.substack slots.output (by decide)) img
    fieldValue := constants.fieldValue
    n0Value := constants.n0Value
    montOne := constants.montOne
    exponentValue := constants.exponentValue
    xReduced := data.x
    yReduced := data.y
    zReduced := data.z
  }

end Discv5.Imported.Secp256k1ECDH.ARM64
