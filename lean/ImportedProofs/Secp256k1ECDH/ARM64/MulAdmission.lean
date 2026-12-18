import ImportedProofs.Secp256k1ECDH.ARM64.MulPool

namespace Discv5.Imported.Secp256k1ECDH.ARM64

open Arm64 (State)
open Crypto.ARM64.Linked (Word)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Secp256k1LiftX (ProjectivePoint)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.P256.ModPow.ARM64 (mask_aligned)
open Secp256k1PublicKey.ARM64 (MulResources)

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
attribute [local irreducible] liftState

theorem Entry.slotValid {s : State} (h : Entry s) {r : Region} {off n : Nat}
    (slice : r = regionSlice (stack s) off n) (fits : off + n ≤ 1312) : r.Valid := by
  rw [slice]
  exact regionSlice_valid _ _ _ h.stackGrant.toReadable.valid fits

theorem Entry.slotAligned {s : State} (h : Entry s) {r : Region} {off n : Nat}
    (slice : r = regionSlice (stack s) off n) (even : off % 8 = 0) : r.base.toNat % 8 = 0 := by
  rw [slice]
  exact stack_aligned h off n even

theorem Entry.mulAdmission {s u t : State} {events setup} {p : ProjectivePoint}
    (h : Entry s) (pool : MulPool s)
    (trace : ValidationTrace s u events) (state : Validated s u)
    (call : MulCall s.pc u t) (lift : peerPoint s = some p)
    (path : LinkedExecution (images s.pc) s setup t) :
    MulResources (mulBase s.pc) t := by
  have slots := mul_stack h state call
  have data := mul_values h state call lift
  have frame := mul_frame h trace state call
  have constants := pool.keep h frame
  have scratch := h.substack slots.scratch (by decide)
  have out := h.substack slots.output (by decide)
  have key := h.substack slots.key (by decide)
  have src := h.substack slots.input (by decide)
  have perm := path.keeps_permissions
  have read (p : Word) (ok : s.mem.canRead p 1 = true) : t.mem.canRead p 1 = true := by
    exact Secp256k1Decompress.ARM64.serial_readable path p 1 ok
  have write (p : Word) (ok : s.mem.canWrite p 1 = true) : t.mem.canWrite p 1 = true := by
    rw [Arm64.Memory.canWrite, allPerm_eq_of_perm perm]
    exact ok
  exact {
    pc := call.pc
    codeValid := pool.codeValid
    live := call.live
    loaded := fun i => path.keeps_code (h.code (.mul i))
    stackAvailable := slots.available
    stackAligned := beq_iff_eq.mpr (mask_aligned _ slots.aligned)
    returnAligned := by
      rw [slots.continuation, BitVec.toNat_add]
      have := h.codeAlignment
      change (s.pc.toNat + 0xa4) % 2 ^ 64 % 4 = 0
      omega
    returnOutside := by rw [slots.continuation]; exact pool.outside
    sourceValid := h.slotValid slots.input (by decide)
    scalarValid := h.slotValid slots.key (by decide)
    outputValid := h.slotValid slots.output (by decide)
    sourceAligned := h.slotAligned slots.input (by decide)
    scalarAligned := h.slotAligned slots.key (by decide)
    outputAligned := h.slotAligned slots.output (by decide)
    modulusValid := pool.modulusValid
    b3Valid := pool.b3Valid
    modulusAligned := pool.modulusAligned
    b3Aligned := pool.b3Aligned
    stackSource := h.separate slots.scratch slots.input (by decide) (by decide)
    stackScalar := h.separate slots.scratch slots.key (by decide) (by decide)
    stackOutput := h.separate slots.scratch slots.output (by decide) (by decide)
    stackCode := fun i => h.stackAway scratch (pool.codeInside i)
    outputCode := fun i => h.stackAway out (pool.codeInside i)
    stackModulus := h.stackAway scratch pool.modulusInside
    outputModulus := h.stackAway out pool.modulusInside
    stackB3 := h.stackAway scratch pool.b3Inside
    outputB3 := h.stackAway out pool.b3Inside
    sourceRead := fun p hit => read p (h.stackGrant.toReadable.bytes p (src p hit))
    scalarRead := fun p hit => read p (h.stackGrant.toReadable.bytes p (key p hit))
    stackRead := fun p hit => read p (h.stackGrant.toReadable.bytes p (scratch p hit))
    stackWrite := fun p hit => write p (h.stackGrant.writes p (scratch p hit))
    outputWrite := fun p hit => write p (h.stackGrant.writes p (out p hit))
    modulusRead := fun p hit => read p (h.imageGrant.bytes p (pool.modulusInside p hit))
    b3Read := fun p hit => read p (h.imageGrant.bytes p (pool.b3Inside p hit))
    modulusValue := constants.modulusValue
    inverseValue := constants.inverseValue
    oneValue := constants.oneValue
    b3Value := constants.b3Value
    reduced := data.reduced
    point := data.valid
  }

end Discv5.Imported.Secp256k1ECDH.ARM64
