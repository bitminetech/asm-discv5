import ImportedProofs.Secp256k1ECDH.X86_64.MulPool

namespace Discv5.Imported.Secp256k1ECDH.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Secp256k1LiftX (ProjectivePoint)
open Crypto.X86_64.Linked (LinkedReplay)
open Secp256k1PointMul.X86_64 (Invocation scopeAt restrict restrict_code restrict_read restrict_write restrict_scoped)
open Secp256k1PointAffine.X86_64 (AuthorityWithin)

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
attribute [local irreducible] liftState

theorem Entry.slotValid {s : Cpu} {a : Authority} (h : Entry s a) {r : Region} {off n : Nat}
    (slice : r = regionSlice (stack s) off n) (fits : off + n ≤ 1264) : r.Valid := by
  rw [slice]
  exact regionSlice_valid _ _ _ h.stackRead.extent fits

theorem Entry.slotAligned {s : Cpu} {a : Authority} (h : Entry s a) {r : Region} {off n : Nat}
    (slice : r = regionSlice (stack s) off n) (even : off % 8 = 0) : r.base.toNat % 8 = 0 := by
  rw [slice]
  exact stack_aligned h off n even

noncomputable def Entry.mulAdmission {s u t : Cpu} {a : Authority} {events setup} {p : ProjectivePoint}
    (h : Entry s a) (pool : MulPool s)
    (trace : ValidationTrace s a u events) (state : Validated s u)
    (call : MulCall s.rip u t) (lift : peerPoint s = some p)
    (path : LinkedReplay (familyAt s.rip) a s setup t) :
    { inv : Invocation (mulBase s.rip) // inv.cpu = t ∧ AuthorityWithin inv.authority a } := by
  have slots := mul_stack h state call
  have data := mul_values h state call lift
  have frame := mul_frame h trace state call
  have constants := pool.keep h frame
  have scratch := h.substack slots.scratch (by decide)
  have out := h.substack slots.output (by decide)
  have key := h.substack slots.key (by decide)
  have src := h.substack slots.input (by decide)
  have linkSlot := h.substack slots.link (by decide)
  have sr := h.separate slots.input slots.output (by decide) (by decide)
  have kr := h.separate slots.output slots.key (by decide) (by decide)
  let scope := scopeAt (mulBase s.rip) t
  let inv : Invocation (mulBase s.rip) := {
    cpu := t
    authority := restrict scope a
    pc := call.pc
    live := call.live
    image := fun i => path.keeps_code (h.executable (.mul i)) (h.code (.mul i))
    codeValid := pool.codeValid
    code := fun i => restrict_code (h.executable (.mul i)) (fun j hit => .inl (.inl ⟨i,
      caller_region_contains_offset _ (pool.codeValid i) j hit⟩))
    continuationCanonical := by
      change canonical (t.mem.readSize .q (t.regs.get .rsp)) = true
      rw [slots.continuation]
      exact h.near 0xc0 (by decide)
    continuationOutside := by
      intro i
      change ¬ (Secp256k1PointMul.X86_64.imageRegion (mulBase s.rip) i).Contains
        (t.mem.readSize .q (t.regs.get .rsp))
      rw [slots.continuation]
      exact pool.outside i
    stackValid := h.slotValid slots.scratch (by decide)
    linkValid := h.slotValid slots.link (by decide)
    aligned := slots.aligned
    sourceValid := h.slotValid slots.input (by decide)
    scalarValid := h.slotValid slots.key (by decide)
    destinationValid := h.slotValid slots.output (by decide)
    sourceAligned := h.slotAligned slots.input (by decide)
    scalarAligned := h.slotAligned slots.key (by decide)
    destinationAligned := h.slotAligned slots.output (by decide)
    modulusValid := pool.modulusValid
    b3Valid := pool.b3Valid
    modulusAligned := pool.modulusAligned
    b3Aligned := pool.b3Aligned
    stackInput := h.separate slots.scratch slots.input (by decide) (by decide)
    stackScalar := h.separate slots.scratch slots.key (by decide) (by decide)
    stackOutput := h.separate slots.scratch slots.output (by decide) (by decide)
    stackCode := fun i => h.stackAway scratch (pool.codeInside i)
    outputCode := fun i => h.stackAway out (pool.codeInside i)
    stackModulus := h.stackAway scratch pool.modulusInside
    outputModulus := h.stackAway out pool.modulusInside
    stackB3 := h.stackAway scratch pool.b3Inside
    outputB3 := h.stackAway out pool.b3Inside
    stackLink := h.separate slots.scratch slots.link (by decide) (by decide)
    outputLink := fun p both => h.separate slots.link slots.output (by decide) (by decide) p both.symm
    inputRead := restrict_read (fun p hit => h.stackRead.read p (src p hit))
      (fun p hit => .inl (.inr (.inr (.inr (.inr ⟨.inl hit, fun w => sr p ⟨hit, w⟩⟩)))))
    scalarRead := restrict_read (fun p hit => h.stackRead.read p (key p hit))
      (fun p hit => .inl (.inr (.inr (.inr (.inr ⟨.inr hit, fun w => kr p ⟨w, hit⟩⟩)))))
    stackRead := restrict_read (fun p hit => h.stackRead.read p (scratch p hit))
      (fun _ hit => .inr (.inl hit))
    stackWrite := restrict_write (fun p hit => h.stackWrite.write p (scratch p hit))
      (fun _ hit => .inl hit)
    linkRead := restrict_read (fun p hit => h.stackRead.read p (linkSlot p hit))
      (fun _ hit => .inl (.inr (.inl hit)))
    outputWrite := restrict_write (fun p hit => h.stackWrite.write p (out p hit)) (fun _ hit => .inr hit)
    modulusRead := restrict_read (fun p hit => h.image.read p (pool.modulusInside p hit))
      (fun _ hit => .inl (.inr (.inr (.inl hit))))
    b3Read := restrict_read (fun p hit => h.image.read p (pool.b3Inside p hit))
      (fun _ hit => .inl (.inr (.inr (.inr (.inl hit)))))
    permissions := restrict_scoped scope a
    modulusValue := constants.modulusValue
    inverseValue := constants.inverseValue
    oneValue := constants.oneValue
    b3Value := constants.b3Value
    reduced := data.reduced
    point := data.valid
  }
  exact ⟨inv, rfl, fun _ ok => ok.1, fun _ ok => ok.1, fun _ ok => ok.1⟩

end Discv5.Imported.Secp256k1ECDH.X86_64
