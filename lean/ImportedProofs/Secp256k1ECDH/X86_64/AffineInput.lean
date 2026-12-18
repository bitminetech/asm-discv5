import ImportedProofs.Secp256k1ECDH.X86_64.AffineStack

namespace Discv5.Imported.Secp256k1ECDH.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Secp256k1PointAffine.X86_64 (callInput callReturn)
open Secp256k1PointDouble (prime montgomeryPoint)
open Secp256k1PointMul (Accumulates)
open Secp256k1PointMul.X86_64 (ValueAt)
open Secp256k1LiftX (ProjectivePoint)
open Discv5.DeriveKeys (encodedPeer)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.X86_64 (store64_outside)
open Crypto.P256.ModPow.X86_64 (read_limbs_of_agreement)

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000

structure AffineInput (s u t : Cpu) (p : ProjectivePoint) : Prop where
  frame : StackFrame s t
  saved : ∀ q, (saveRegion s).Contains q → t.mem.read q = u.mem.read q
  x : (readLimbs t.mem (callInput t).base).value < prime
  y : (readLimbs t.mem ((callInput t).base + 32#64)).value < prime
  z : (readLimbs t.mem ((callInput t).base + 64#64)).value < prime
  computed : Accumulates (encodedPeer p) (scalarWords s).value
    (montgomeryPoint (readLimbs t.mem (callInput t).base).value
      (readLimbs t.mem ((callInput t).base + 32#64)).value
      (readLimbs t.mem ((callInput t).base + 64#64)).value)

theorem affine_input {s u v t : Cpu} {a : Authority} {p} (h : Entry s a) (result : Product s u v p)
    (call : AffineCall s.rip v t) : AffineInput s u t p := by
  have slots := affine_stack h result call
  have loc : callInput t = productSlot s := slots.input
  have valid := h.slotValid slots.link (by decide)
  have outside (q : Val) (apart : ¬ (callReturn t).Contains q) : t.mem.read q = v.mem.read q := by
    have far := caller_outside_delta _ valid q apart
    unfold callReturn at far
    rw [call.stack] at far
    rw [call.memory]
    exact store64_outside _ _ _ _ far
  have same (off : Nat) (fit : off + 32 ≤ 96) :
      (readLimbs t.mem ((callInput t).base + BitVec.ofNat 64 off)).value =
      ValueAt v.mem ((productSlot s).base + BitVec.ofNat 64 off) := by
    rw [value_read, ← loc]
    have validInput := h.slotValid slots.input (by decide)
    have sep := h.separate slots.link slots.input (by decide) (by decide)
    exact congrArg Crypto.P256.ModAdd.Words.value (read_limbs_of_agreement v.mem t.mem
      (regionSlice (callInput t) off 32) (regionSlice_valid _ _ _ validInput fit)
      (by change 32 ≤ 32; decide) (fun q hit => outside q (fun used =>
        sep q ⟨used, regionSlice_inside _ _ _ validInput fit q hit⟩)))
  have frame : StackFrame s t := fun q apart =>
    (outside q (fun hit => apart (h.substack slots.link (by decide) q hit))).trans (result.frame q apart)
  have keep (q : Val) (hit : (saveRegion s).Contains q) : t.mem.read q = u.mem.read q := by
    have area : saveRegion s = regionSlice (stack s) 1216 48 := rfl
    exact (outside q (fun used => h.separate slots.link area (by decide) (by decide) q ⟨used, hit⟩)).trans
      (result.saved q hit)
  have sx := same 0 (by decide)
  simp only [BitVec.add_zero] at sx
  have sy := same 32 (by decide)
  have sz := same 64 (by decide)
  refine ⟨frame, keep, ?_, ?_, ?_, ?_⟩
  · rw [sx]; exact result.reduced.x
  · rw [sy]; exact result.reduced.y
  · rw [sz]; exact result.reduced.z
  · rw [sx, sy, sz]; exact result.computed

end Discv5.Imported.Secp256k1ECDH.X86_64
