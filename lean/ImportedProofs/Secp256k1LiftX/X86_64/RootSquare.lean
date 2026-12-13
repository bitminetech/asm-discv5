import ImportedProofs.Secp256k1LiftX.X86_64.Radicand
import ImportedProofs.Secp256k1LiftX.X86_64.Candidate
import ImportedProofs.Secp256k1LiftX.X86_64.SquareAccess
import Proofs.P256PointLoad.WordMemory

namespace Discv5.Imported.Secp256k1LiftX.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.P256.ModPow (encodeMont)
open Crypto.P256.ModPow.X86_64 (initialBase initialExp)
open Crypto.P256.PointLoad.X86_64 (slotWords)
open Crypto.P256.PointLoad (words_value_injective)
open Discv5.Imported.Secp256k1PointAffine.X86_64 (restrictAuthority PowerAdmission)

def squareMatches (x : Nat) : Prop := rootCandidate x ^ 2 % prime = rhs x

theorem limbs_preserved {m n : Mem} (r : Region) (valid : r.Valid) (size : 32 ≤ r.bytes)
    (same : ∀ p, r.Contains p → m.read p = n.read p) :
    readLimbs m r.base = readLimbs n r.base :=
  limbs_unchanged (fun i fit => same _ (caller_region_contains_offset r valid i (by omega)))

abbrev SquarePower (s : Cpu) (a : Authority) :=
  PowerAdmission (Routine.address s.rip .power) (CallSite.candidate.enter (radicandState s))
    (restrictAuthority (scope s) a)

def rootTrace {s : Cpu} {a : Authority} (c : SquarePower s a) :=
  (radicandTrace s ++ (CallSite.candidate.enterTrace (radicandState s) ++ c.invocation.trace)) ++
    CallSite.squareY.fieldTrace c.invocation.returned

structure RootSquared (s t : Cpu) (a : Authority) : Prop where
  location : t.rip = s.rip + 0x10f#64
  context : BodyContext s t
  parity : t.regs.get .r12 = (tagByte s).zeroExtend 64
  x : (readLimbs t.mem (s.regs.get .rdi)).value = encodeMont prime (coordinate s).value
  root : (slotWords t 64).value = encodeMont prime (rootCandidate (coordinate s).value)
  square : slotWords t 96 = slotWords t 32 ↔ squareMatches (coordinate s).value
  frame : ∀ p, ¬(workingStack s).Contains p → ¬(xOutput s).Contains p →
    t.mem.read p = (pushedMemory s 6).read p
  trace : ∃ c : SquarePower s a,
    LinkedReplay (family s.rip) (restrictAuthority (scope s) a) s (rootTrace c) t ∧
    BodyContext s c.invocation.returned ∧ c.invocation.returned.rip = s.rip + 0xf8#64 ∧
    initialExp (CallSite.candidate.enter (radicandState s)) = Secp256k1LiftX.sqrtExponent ∧
    FieldOutcome .squareY s c.invocation.returned a

theorem slot_read (t : Cpu) (off : Val) : slotWords t off =
    readLimbs t.mem (t.regs.get .rsp + off) := rfl

attribute [local irreducible] CallSite.enter CallSite.afterField radicandState readLimbs

set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
theorem Invocation.compute_square {s : Cpu} {a : Authority} (h : Invocation s a)
    (ready : RadicandReady s a) : ∃ out, RootSquared s out a := by
  let t := radicandState s
  let x := (coordinate s).value
  have past := ready.trace
  obtain ⟨called, _, _⟩ := h.restrict.linked_call .candidate ready.context ready.pc past
  have operands := h.restrict.operand_mem (site := .candidate) ready.context ready.pc called
  have datum : initialBase (CallSite.candidate.enter t) = encodeMont prime (rhs x) := by
    have value := congrArg Crypto.P256.ModAdd.Words.value operands.1
    exact value.trans ready.rhs
  have bound : initialBase (CallSite.candidate.enter t) < prime := by
    rw [datum]
    exact Nat.mod_lt _ prime_pos
  obtain ⟨u, events, toRoot, pc, ctx, parity, raised, unchanged, c, returned, traceEq, exp⟩ := h.candidate_child ready.context ready.pc past bound
  subst u events
  let u := c.invocation.returned
  have root : (readLimbs u.mem (CallSite.squareY.leftRegion s).base).value =
      encodeMont prime (rootCandidate x) := by
    have slot : (CallSite.squareY.leftRegion s).base = t.regs.get .rsp + 64#64 := by
      change (regionSlice (stackReserve s) 248 32).base = _
      rw [stackReserve, Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (by decide), ready.context.stack]
      bv_omega
    rw [slot, raised, datum, candidate_encoded]
  have powers := past.append toRoot
  have small : (readLimbs u.mem (CallSite.squareY.leftRegion s).base).value < prime := by
    rw [root]
    exact Nat.mod_lt _ prime_pos
  have run := h.field_step .squareY (by decide) ctx pc powers small small
  let out := CallSite.squareY.afterField u
  have computed := run.exactPath
  have powerFrame := regionSlice_inside (stackReserve s) 0 184 h.stackRead.extent (by change 184 ≤ 432; decide)
  have powerResult := regionSlice_inside (stackReserve s) 248 32 h.stackRead.extent (by change 280 ≤ 432; decide)
  have squareFrame := regionSlice_inside (stackReserve s) 128 56 h.stackRead.extent (by change 184 ≤ 432; decide)
  have squareResult := regionSlice_inside (stackReserve s) 280 32 h.stackRead.extent (by change 312 ≤ 432; decide)
  have keepX : readLimbs u.mem (s.regs.get .rdi) = readLimbs t.mem (s.regs.get .rdi) := by
    apply limbs_preserved (outputRegion s) h.outputRead.extent (by change 32 ≤ 96; decide)
    intro p output
    exact unchanged p (fun hit => h.stackOutput p ⟨powerFrame _ hit, output⟩)
      (fun hit => h.stackOutput p ⟨powerResult _ hit, output⟩)
  let rhsRegion := regionSlice (stackReserve s) 216 32
  have rhsValid : rhsRegion.Valid := regionSlice_valid (stackReserve s) 216 32 h.stackRead.extent
    (by change 248 ≤ 432; decide)
  have rhsKept : readLimbs u.mem rhsRegion.base = readLimbs t.mem rhsRegion.base := by
    apply limbs_preserved rhsRegion rhsValid (by change 32 ≤ 32; decide)
    intro p hit
    apply unchanged p
    · exact fun before => regionSlices_disjoint (stackReserve s) 0 184 216 32 h.stackRead.extent
        (by decide) (by change 248 ≤ 432; decide) p ⟨before, hit⟩
    · exact fun write => regionSlices_disjoint (stackReserve s) 216 32 248 32 h.stackRead.extent
        (by decide) (by change 280 ≤ 432; decide) p ⟨hit, write⟩
  have afterRhs := run.keeps_limbs rhsRegion rhsValid (by change 32 ≤ 32; decide)
    (regionSlices_disjoint (stackReserve s) 128 56 216 32 h.stackRead.extent
      (by decide) (by change 248 ≤ 432; decide))
    (fun p pair => regionSlices_disjoint (stackReserve s) 216 32 280 32 h.stackRead.extent
      (by decide) (by change 312 ≤ 432; decide) p pair.symm)
  have rhsNow : (slotWords out 32).value = encodeMont prime (rhs x) := by
    have address : out.regs.get .rsp + 32#64 = rhsRegion.base := by
      change out.regs.get .rsp + 32#64 = (regionSlice (stackReserve s) 216 32).base
      rw [run.context.stack, stackReserve, Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (by decide)]
      bv_omega
    rw [slot_read]
    change (readLimbs out.mem (out.regs.get .rsp + 32#64)).value = _
    rw [address, afterRhs, rhsKept]
    exact ready.rhs
  have powerStable : PreserveFrame s t u := by
    intro p stack _
    exact unchanged p (fun hit => stack (h.working_slice 0 184 (by decide) p hit))
      (fun hit => stack (h.working_slice 248 32 (by decide) p hit))
  have squareStable : PreserveFrame s u out :=
    run.preservesFrame h (fun p hit => .inl (h.working_slice 280 32 (by decide) p hit))
  have frame := powerStable.trans squareStable
  refine ⟨out, run.next, run.context, run.parity.trans (parity.trans ready.parity), ?_, ?_, ?_,
    (fun p stack output => (frame p stack output).trans (ready.frame p stack output)),
    ⟨c, powers.append computed, ctx, pc, exp, run⟩⟩
  · rw [show readLimbs out.mem (s.regs.get .rdi) = _ from run.keeps_limbs (outputRegion s)
      h.outputRead.extent (by change 32 ≤ 96; decide)
      (disjoint_subsets h.stackOutput squareFrame (fun _ p => p))
      (disjoint_subsets h.stackOutput squareResult (fun _ p => p))]
    change (readLimbs u.mem (s.regs.get .rdi)).value = _
    rw [keepX]
    exact ready.x
  · have keep := run.keeps_limbs (CallSite.squareY.leftRegion s)
      (regionSlice_valid (stackReserve s) 248 32 h.stackRead.extent (by change 280 ≤ 432; decide))
      (by change 32 ≤ 32; decide)
      (regionSlices_disjoint (stackReserve s) 128 56 248 32 h.stackRead.extent
        (by decide) (by change 280 ≤ 432; decide))
      (fun p pair => regionSlices_disjoint (stackReserve s) 248 32 280 32 h.stackRead.extent
        (by decide) (by change 312 ≤ 432; decide) p pair.symm)
    have address : out.regs.get .rsp + 64#64 = (CallSite.squareY.leftRegion s).base := by
      change out.regs.get .rsp + 64#64 = (regionSlice (stackReserve s) 248 32).base
      rw [run.context.stack, stackReserve, Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (by decide)]
      bv_omega
    rw [slot_read]
    change (readLimbs out.mem (out.regs.get .rsp + 64#64)).value = _
    rw [address, keep, root]
  · rw [← words_value_injective.eq_iff, rhsNow]
    have address : out.regs.get .rsp + 96#64 = (CallSite.squareY.resultRegion s).base := by
      change out.regs.get .rsp + 96#64 = (regionSlice (stackReserve s) 280 32).base
      rw [run.context.stack, stackReserve, Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (by decide)]
      bv_omega
    rw [slot_read]
    change (readLimbs out.mem (out.regs.get .rsp + 96#64)).value = _ ↔ _
    rw [address, run.value]
    change multiply (readLimbs u.mem (CallSite.squareY.leftRegion s).base).value
      (readLimbs u.mem (CallSite.squareY.leftRegion s).base).value = encodeMont prime (rhs x) ↔ _
    rw [root]
    exact square_check x

end Discv5.Imported.Secp256k1LiftX.X86_64
