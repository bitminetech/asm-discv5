import ImportedProofs.Secp256k1LiftX.X86_64.TagValue
import ImportedProofs.Secp256k1LiftX.X86_64.WorkingMemory

namespace Discv5.Imported.Secp256k1LiftX.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside disjoint_subsets)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.P256.ModPow (encodeMont)
open Crypto.X86_64.Linked (LinkedReplay)
open Discv5.Imported.Secp256k1PointAffine.X86_64 (restrictAuthority)

def encodedX (s : Cpu) := CallSite.encode.afterField (initialized s)
def squaredX (s : Cpu) := CallSite.squareX.afterField (encodedX s)
def cubedX (s : Cpu) := CallSite.cube.afterField (squaredX s)
def radicandState (s : Cpu) := CallSite.radicand.afterField (cubedX s)

attribute [local irreducible] CallSite.afterField initialized readLimbs

def radicandTrace (s : Cpu) :=
  (((initialTrace s ++ CallSite.encode.fieldTrace (initialized s)) ++
    CallSite.squareX.fieldTrace (encodedX s)) ++ CallSite.cube.fieldTrace (squaredX s)) ++
      CallSite.radicand.fieldTrace (cubedX s)

structure RadicandStages (s : Cpu) (a : Authority) : Prop where
  initialPC : (initialized s).rip = s.rip + 0x8b#64
  initialContext : BodyContext s (initialized s)
  encode : FieldOutcome .encode s (initialized s) a
  square : FieldOutcome .squareX s (encodedX s) a
  cube : FieldOutcome .cube s (squaredX s) a
  add : FieldOutcome .radicand s (cubedX s) a

structure RadicandReady (s : Cpu) (a : Authority) : Prop where
  pc : (radicandState s).rip = s.rip + 0xdf#64
  context : BodyContext s (radicandState s)
  parity : (radicandState s).regs.get .r12 = (tagByte s).zeroExtend 64
  x : (readLimbs (radicandState s).mem (s.regs.get .rdi)).value = encodeMont prime (coordinate s).value
  rhs : (readLimbs (radicandState s).mem ((CallSite.candidate.leftRegion s).base)).value =
    encodeMont prime (Secp256k1LiftX.rhs (coordinate s).value)
  frame : ∀ p, ¬(workingStack s).Contains p → ¬(xOutput s).Contains p →
    (radicandState s).mem.read p = (pushedMemory s 6).read p
  trace : LinkedReplay (family s.rip) (restrictAuthority (scope s) a) s (radicandTrace s) (radicandState s)
  stages : RadicandStages s a

theorem FieldOutcome.keep_x {s t : Cpu} {a : Authority} {site : CallSite} (h : Invocation s a)
    (effect : FieldOutcome site s t a) (inside : ∀ p, (site.resultRegion s).Contains p → (stackReserve s).Contains p) :
    readLimbs (site.afterField t).mem (s.regs.get .rdi) = readLimbs t.mem (s.regs.get .rdi) := by
  exact effect.keeps_limbs (outputRegion s) h.outputRead.extent (by change 32 ≤ 96; decide)
    (disjoint_subsets h.stackOutput (regionSlice_inside (stackReserve s) 128 56 h.stackRead.extent
      (by change 184 ≤ 432; decide)) (fun _ p => p))
    (disjoint_subsets h.stackOutput inside (fun _ p => p))

private theorem montBound (n : Nat) : encodeMont prime n < prime := Nat.mod_lt _ prime_pos

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3500000 in
theorem Invocation.compute_radicand {s : Cpu} {a : Authority} (h : Invocation s a)
    (tag : recognizedTag (tagByte s)) (reduced : (coordinate s).value < prime) : RadicandReady s a := by
  let x := (coordinate s).value
  obtain ⟨pc, ctx, loaded, start⟩ := h.initialize tag reduced
  have raw : (readLimbs (initialized s).mem (CallSite.encode.leftRegion s).base).value = x := by
    have address : (CallSite.encode.leftRegion s).base = (initialized s).regs.get .rsp := by
      change (regionSlice (stackReserve s) 184 32).base = _
      rw [stackReserve, Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (by decide), ctx.stack]
    rw [address, loaded]
  have r2 : (readLimbs (initialized s).mem (CallSite.encode.rightRegion s).base).value = 0x1000007a2000e90a1 := by
    change (readLimbs (initialized s).mem (s.rip + 0x13a0#64)).value = _
    rw [h.image_limbs start (off := 0x13a0) (by decide)]
    have value := h.montR2
    change (readLimbs s.mem (s.rip + 0x1358#64 + 72#64)).value = _ at value
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using value
  have code := h.field_step .encode (by decide) ctx pc start
    (by rw [raw]; exact reduced) (by rw [r2]; decide +kernel)
  have montX : (readLimbs (encodedX s).mem (s.regs.get .rdi)).value = encodeMont prime x := by
    have value := code.value
    change (readLimbs (encodedX s).mem (s.regs.get .rdi + 0#64)).value = _ at value
    simp only [BitVec.add_zero] at value
    rw [value, raw, r2]
    exact encode_input x reduced
  have encoded := code.exactPath
  have runX := start.append encoded
  have xSmall : (readLimbs (encodedX s).mem (s.regs.get .rdi)).value < prime := by rw [montX]; exact montBound _
  have xSlot : (readLimbs (encodedX s).mem (CallSite.squareX.leftRegion s).base).value < prime := by
    have address : (CallSite.squareX.leftRegion s).base = s.regs.get .rdi := BitVec.add_zero _
    rw [address]
    exact xSmall
  have square : FieldOutcome .squareX s (encodedX s) a := h.field_step .squareX (by decide) code.context code.next runX xSlot xSlot
  have squareValue : (readLimbs (squaredX s).mem (CallSite.cube.leftRegion s).base).value = encodeMont prime (x * x) := by
    have value := square.value
    change (readLimbs (squaredX s).mem (CallSite.cube.leftRegion s).base).value =
      multiply (readLimbs (encodedX s).mem (s.regs.get .rdi + 0#64)).value
        (readLimbs (encodedX s).mem (s.regs.get .rdi + 0#64)).value at value
    rw [value, BitVec.add_zero, montX, encode_mul]
  have slot216 (p : Val) : (regionSlice (stackReserve s) 216 32).Contains p → (stackReserve s).Contains p :=
    regionSlice_inside _ _ _ h.stackRead.extent (by change 248 ≤ 432; decide) p
  have squareX : (readLimbs (squaredX s).mem (s.regs.get .rdi)).value = encodeMont prime x := by
    rw [show readLimbs (squaredX s).mem (s.regs.get .rdi) = _ from FieldOutcome.keep_x h square slot216, montX]
  have squared := square.exactPath
  have runSquare := runX.append squared
  have cubeRight : (readLimbs (squaredX s).mem (CallSite.cube.rightRegion s).base).value = encodeMont prime x := by
    have address : (CallSite.cube.rightRegion s).base = s.regs.get .rdi := BitVec.add_zero _
    rw [address]
    exact squareX
  have cube : FieldOutcome .cube s (squaredX s) a := h.field_step .cube (by decide) square.context square.next runSquare
    (by rw [squareValue]; exact montBound _) (by rw [cubeRight]; exact montBound _)
  have cubeValue : (readLimbs (cubedX s).mem (CallSite.radicand.leftRegion s).base).value = encodeMont prime (x * x * x) := by
    have value := cube.value
    change (readLimbs (cubedX s).mem (CallSite.radicand.leftRegion s).base).value = _ at value
    rw [value, squareValue, cubeRight]
    exact encode_mul (x * x) x
  have cubeX : (readLimbs (cubedX s).mem (s.regs.get .rdi)).value = encodeMont prime x := by
    rw [show readLimbs (cubedX s).mem (s.regs.get .rdi) = _ from FieldOutcome.keep_x h cube slot216, squareX]
  have cubed := cube.exactPath
  have runCube := runSquare.append cubed
  have seven : (readLimbs (cubedX s).mem (CallSite.radicand.rightRegion s).base).value = encodeMont prime 7 := by
    change (readLimbs (cubedX s).mem (s.rip + 0x1488#64)).value = _
    rw [show readLimbs (cubedX s).mem (s.rip + 0x1488#64) = _ from
      h.image_limbs runCube (off := 0x1488) (by decide)]
    exact h.montSeven
  have add : FieldOutcome .radicand s (cubedX s) a := h.field_step .radicand (by decide) cube.context cube.next runCube
    (by rw [cubeValue]; exact montBound _) (by rw [seven]; exact montBound _)
  have added := add.exactPath
  have encodedFrame : PreserveFrame s (initialized s) (encodedX s) := by
    apply code.preservesFrame h
    intro p hit
    exact .inr hit
  have squareFrame : PreserveFrame s (encodedX s) (squaredX s) :=
    square.preservesFrame h (fun p hit => .inl (h.working_slice 216 32 (by decide) p hit))
  have cubeFrame : PreserveFrame s (squaredX s) (cubedX s) :=
    cube.preservesFrame h (fun p hit => .inl (h.working_slice 216 32 (by decide) p hit))
  have addedFrame : PreserveFrame s (cubedX s) (radicandState s) :=
    add.preservesFrame h (fun p hit => .inl (h.working_slice 216 32 (by decide) p hit))
  have frame : PreserveFrame s (initialized s) (radicandState s) :=
    ((encodedFrame.trans squareFrame).trans cubeFrame).trans addedFrame
  refine ⟨add.next, add.context,
    add.parity.trans (cube.parity.trans (square.parity.trans (code.parity.trans (h.initial_tag tag)))),
    ?_, ?_, (fun p stack output => (frame p stack output).trans
      (h.initial_preservesFrame tag p stack)), runCube.append added, ⟨pc, ctx, code, square, cube, add⟩⟩
  · rw [show readLimbs (radicandState s).mem (s.regs.get .rdi) = _ from
      FieldOutcome.keep_x h add slot216, cubeX]
  · have value := add.value
    change (readLimbs (radicandState s).mem (CallSite.candidate.leftRegion s).base).value = _ at value
    rw [value, cubeValue, seven]
    change (encodeMont prime (x * x * x) + encodeMont prime 7) % prime = _
    rw [encode_add]
    rw [Secp256k1LiftX.rhs, show x ^ 3 = x * x * x by ring]
    exact (encode_mod _).symm

end Discv5.Imported.Secp256k1LiftX.X86_64
