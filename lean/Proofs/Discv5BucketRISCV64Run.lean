import Requirements.Discv5BucketRISCV64
import Proofs.Discv5BucketRISCV64Return
import Proofs.Discv5BucketRISCV64Deterministic

namespace Discv5.Bucket.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link pointer rightPointer nodePrefix readNodeId idByte)

def entryTrace (s : Machine) (base : Address) : List Access :=
  [observe base (siteAt 0) 0] ++ spillTrace s base 13 ++ invokeTrace base

theorem entry_path {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    BodyReplay base (link s) s (entryTrace s base) (entered p s base) := by
  exact ((allocate_stack entry).append (spill_path entry 13 (by decide))).append (invoke entry)

theorem entry_trace_length (s : Machine) (base : Address) : (entryTrace s base).length = 16 := rfl

theorem exit_trace_length (s : Machine) (base : Address) : (exitTrace s base).length = 15 := rfl

theorem adjust_trace_length (base d : Address) : (adjustTrace base d).length ≤ 4 := by
  by_cases h : d.toNat ≤ 240 <;> simp [adjustTrace, h]

theorem entered_child_memory (p : Placement) (s : Machine) (base : Address) :
    (entered p s base).mem = (spillMemory p s 13).mem := push_mem p s base 13

theorem node_agrees {a b : LinuxMapping} {addr address : Address}
    (bytes : ∀ i < 32, idByte a addr i = idByte b address i) : readNodeId a addr = readNodeId b address := by
  have loop (length i : Nat) (within : i + length ≤ 32) : nodePrefix a addr i length = nodePrefix b address i length := by
    induction length generalizing i with
    | zero => rfl
    | succ length ih =>
      simp only [nodePrefix, bytes i (by omega), ih (i + 1) (by omega)]
  exact loop 32 0 (by decide)

theorem loan_byte {r : Region} {i : Nat} (valid : r.Valid) (width : r.size = 32) (fit : i < 32) :
    r.Contains (r.base + BitVec.ofNat 64 i) := by
  change r.base.toNat + r.size ≤ 2^64 at valid
  unfold Region.Contains
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt (show r.base.toNat + i < 2^64 by omega)]
  omega

theorem child_left_byte {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (i : Nat) (fit : i < 32) : idByte (view p (entered p s base)) (pointer (entered p s base)) i =
      idByte (view p s) (localId s).base i := by
  have addr := congrArg Region.base (entered_view_left p s base)
  change pointer (entered p s base) = (localId s).base at addr
  unfold idByte
  rw [addr]
  exact view_ids_stable entry (entered_frame entry) (.inl (loan_byte entry.leftValid rfl fit))

theorem child_right_byte {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (i : Nat) (fit : i < 32) : idByte (view p (entered p s base)) (rightPointer (entered p s base)) i =
      idByte (view p s) (candidateId s).base i := by
  have addr := congrArg Region.base (entered_view_right entry)
  change rightPointer (entered p s base) = (candidateId s).base at addr
  unfold idByte
  rw [addr]
  exact view_ids_stable entry (entered_frame entry) (.inr (loan_byte entry.rightValid rfl fit))

def measuredDistance (p : Placement) (s : Machine) : Nat :=
  Discv5.LogDistance.reference (recordedLocal p s) (recordedCandidate p s)

theorem child_reference (logProof : Discv5.LogDistance.RISCV64.EqualStatement) {p : Placement} {s t : Machine} {base : Address}
    {trace : List Discv5.LogDistance.RISCV64.Access} (entry : Entry p s base)
    (done : Discv5.LogDistance.RISCV64.Completed (target base) (entered p s base) t trace) :
    t.regs.get? .x10 = some (BitVec.ofNat 64 (measuredDistance p s)) := by
  have value := logProof.reference _ _ _ _ _ (callee_entry entry) done
  rw [node_agrees (child_left_byte entry), node_agrees (child_right_byte entry)] at value
  exact value

theorem bucket_value (p : Placement) (s : Machine) :
    thresholdValue (BitVec.ofNat 64 (measuredDistance p s)) =
      BitVec.ofNat 64 (reference (recordedLocal p s) (recordedCandidate p s)) := by
  have bitLengthBound (x : BitVec 256) (n : Nat) : Discv5.LogDistance.bitLengthUpTo x n ≤ n := by
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih =>
      unfold Discv5.LogDistance.bitLengthUpTo
      split <;> omega
  have fit : measuredDistance p s ≤ 256 := bitLengthBound _ 256
  let d := measuredDistance p s
  have small : d < 2^64 := by change d ≤ 256 at fit; omega
  have decoded : (BitVec.ofNat 64 d).toNat = d := by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  change thresholdValue (BitVec.ofNat 64 d) = BitVec.ofNat 64 (d - 240)
  unfold thresholdValue
  rw [decoded]
  by_cases h : d ≤ 240
  · simp [h]
  · rw [if_neg h]
    apply BitVec.eq_of_toNat_eq
    have order : 240#64 ≤ BitVec.ofNat 64 d := by
      change 240 ≤ (BitVec.ofNat 64 d).toNat
      rw [decoded]
      omega
    rw [BitVec.toNat_sub_of_le order, decoded]
    change d - 240 = (d - 240) % 2^64
    rw [Nat.mod_eq_of_lt (by omega)]

theorem run_bucket (logProof : Discv5.LogDistance.RISCV64.EqualStatement)
    {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    ∃ t trace childFinal, Completed base s t trace ∧ trace.length ≤ 350 ∧
      trace.caller = entryTrace s base ∧
      Discv5.LogDistance.RISCV64.Completed (target base) (entered p s base) childFinal trace.callee ∧
      trace.resumed = adjustTrace base (BitVec.ofNat 64 (measuredDistance p s)) ++ exitTrace s base ∧
      t.regs.get? .x10 = some (BitVec.ofNat 64 (reference (recordedLocal p s) (recordedCandidate p s))) ∧
      Frame p s t ∧ t.regs.get? .PC = some (link s) ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧
      (∀ i < 13, savedGpr t i = savedGpr s i) := by
  let child := entered p s base
  let childMap := view p child
  have childEntry := callee_entry entry
  obtain ⟨finished, calleeTrace, returned, bound, _⟩ := logProof.termination childMap child (target base) childEntry
  have abi := logProof.abi _ _ _ _ _ childEntry returned
  have resumePc : finished.regs.get? .PC = some (resume base) := abi.1.trans (congrArg some (entered_view_link p s base))
  have sp := abi.2.1.trans (entered_sp p s base)
  have restoredFrame := (entered_frame entry).logFrame abi.2.2.2
  have memory := abi.2.2.2.memory.trans (entered_child_memory p s base)
  have raw := child_reference logProof entry returned
  obtain ⟨mid, adjusting, midFrame, midPC, result, midMem, midSp⟩ := adjust_bucket entry restoredFrame resumePc raw
  obtain ⟨final, exiting, finalFrame, finalPC, unchangedResult, stackRestored, regs⟩ :=
    exit_bucket entry midFrame midPC (midSp.trans sp) (midMem.trans memory)
  refine ⟨final, ⟨entryTrace s base, calleeTrace, _⟩, finished,
    ⟨child, finished, entry_path entry, entered_pc p s base, returned, resumePc, adjusting.append exiting, finalPC⟩,
    ?_, rfl, returned, rfl, ?_, finalFrame, finalPC, stackRestored, regs⟩
  · change (entryTrace s base).length + calleeTrace.length + (_ ++ exitTrace s base).length ≤ 350
    rw [entry_trace_length, List.length_append, exit_trace_length]
    have adjustment := adjust_trace_length base (BitVec.ofNat 64 (measuredDistance p s))
    omega
  · exact (unchangedResult.trans result).trans (congrArg some (bucket_value p s))

theorem complete_unique (logProof : Discv5.LogDistance.RISCV64.EqualStatement)
    {p : Placement} {s t u : Machine} {base : Address} {a b : Transcript} (entry : Entry p s base)
    (runA : Completed base s t a) (runB : Completed base s u b) : t = u ∧ a = b := by
  have enteredState := entered_pc p s base
  have outside := target_outside entry
  have canonical := entry_path entry
  obtain ⟨childA, resumedA, partA, childPCA, childRunA, resumedPCA, tailA, outA⟩ := runA
  obtain ⟨childB, resumedB, partB, childPCB, childRunB, resumedPCB, tailB, outB⟩ := runB
  obtain ⟨childEqA, traceA⟩ := BodyReplay.deterministic entry outside partA canonical childPCA enteredState
  obtain ⟨childEqB, traceB⟩ := BodyReplay.deterministic entry outside partB canonical childPCB enteredState
  subst childA
  subst childB
  obtain ⟨normal, expected, _, _, unique⟩ := logProof.termination _ _ _ (callee_entry entry)
  obtain ⟨stateA, childA⟩ := unique _ _ childRunA
  obtain ⟨stateB, childB⟩ := unique _ _ childRunB
  subst resumedA
  subst resumedB
  obtain ⟨same, tailEq⟩ := BodyReplay.deterministic entry
    (fun mem => entry.linkApart.1 (.inl mem)) tailA tailB outA outB
  refine ⟨same, ?_⟩
  cases a
  cases b
  congr
  · exact traceA.trans traceB.symm
  · exact childA.trans childB.symm

end Discv5.Bucket.RISCV64
