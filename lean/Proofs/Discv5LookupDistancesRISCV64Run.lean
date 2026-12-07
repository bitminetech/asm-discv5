import Requirements.Discv5LookupDistancesRISCV64
import Proofs.Discv5LookupDistancesRISCV64ScalarReplay
import Proofs.Discv5LookupDistancesRISCV64Deterministic
import Proofs.Discv5LogDistanceEthLib

namespace Discv5.LookupDistances.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link pointer rightPointer nodePrefix readNodeId idByte)
open Discv5.Bucket.RISCV64 (Placement view push_mem spillMemory savedGpr)

def entryTrace (s : Machine) (base : Address) : List Access :=
  [observe base (siteAt 0) 0] ++ spillTrace s base 13 ++ invokeTrace base

theorem entry_path {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    BodyReplay base (link s) s (entryTrace s base) (entered p s base) := by
  exact ((allocate_stack entry).append (spill_path entry 13 (by decide))).append (invoke entry)

theorem entry_trace_length (s : Machine) (base : Address) : (entryTrace s base).length = 15 := rfl

theorem exit_trace_length (s : Machine) (base : Address) : (exitTrace s base).length = 15 := rfl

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
      idByte (view p s) (targetId s).base i := by
  have addr := congrArg Region.base (entered_view_left p s base)
  change pointer (entered p s base) = (targetId s).base at addr
  unfold idByte
  rw [addr]
  exact view_ids_stable entry (entered_frame entry) (.inl (loan_byte entry.leftValid rfl fit))

theorem child_right_byte {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (i : Nat) (fit : i < 32) : idByte (view p (entered p s base)) (rightPointer (entered p s base)) i =
      idByte (view p s) (remoteId s).base i := by
  have addr := congrArg Region.base (entered_view_right p s base)
  change rightPointer (entered p s base) = (remoteId s).base at addr
  unfold idByte
  rw [addr]
  exact view_ids_stable entry (entered_frame entry) (.inr (loan_byte entry.rightValid rfl fit))

def measuredDistance (p : Placement) (s : Machine) : Nat :=
  Discv5.LogDistance.reference (recordedTarget p s) (recordedRemote p s)

theorem child_reference (logProof : Discv5.LogDistance.RISCV64.EqualStatement) {p : Placement} {s t : Machine} {base : Address}
    {trace : List Discv5.LogDistance.RISCV64.Access} (entry : Entry p s base)
    (done : Discv5.LogDistance.RISCV64.Completed (target base) (entered p s base) t trace) :
    t.regs.get? .x10 = some (BitVec.ofNat 64 (measuredDistance p s)) := by
  have value := logProof.reference _ _ _ _ _ (callee_entry entry) done
  rw [node_agrees (child_left_byte entry), node_agrees (child_right_byte entry)] at value
  exact value

structure Execution (p : Placement) (base : Address) (initial final : Machine) (trace : Transcript) : Prop where
  completed : Completed base initial final trace
  length : trace.length ≤ 393
  reference : let expected := reference (recordedTarget p initial) (recordedRemote p initial)
              output final = (some expected.1, some expected.2)
  frame : Frame p initial final
  pc : final.regs.get? .PC = some (link initial)
  stack : final.regs.get? .x2 = initial.regs.get? .x2
  saved : ∀ i < 13, savedGpr final i = savedGpr initial i
  traces : ∃ childFinal path, trace.caller = entryTrace initial base ∧
    Discv5.LogDistance.RISCV64.Completed (target base) (entered p initial base) childFinal trace.callee ∧
    (scalarRun 48 (scalarStart (measuredDistance p initial))).map Prod.snd = some path ∧
    trace.resumed = path.map (scalarEvent base) ++ exitTrace initial base

private theorem starting_reads {s : Machine} {d : Nat} (found : s.regs.get? .x10 = some (BitVec.ofNat 64 d)) :
    ∀ r v, (scalarStart d).get r = some v → r.machineRead s = some v := by
  intro r v known
  cases r <;> simp [scalarStart] at known
  · exact congrArg some known
  · exact found.trans (congrArg some known)

set_option maxRecDepth 7000 in
theorem run_lookup (callee : Discv5.LogDistance.RISCV64.EqualStatement)
    {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    ∃ t trace, Execution p base s t trace := by
  let child := entered p s base
  let childMap := view p child
  have childEntry := callee_entry entry
  obtain ⟨resumeState, childTrace, returned, bound, _⟩ := callee.termination childMap child (target base) childEntry
  have abi := callee.abi _ _ _ _ _ childEntry returned
  have resumePc : resumeState.regs.get? .PC = some (resume base) :=
    abi.1.trans (congrArg some (entered_view_link p s base))
  have sp := abi.2.1.trans (entered_sp p s base)
  have restoredFrame := (entered_frame entry).logFrame abi.2.2.2
  have memory := abi.2.2.2.memory.trans (entered_child_memory p s base)
  have raw := child_reference callee entry returned
  let d := measuredDistance p s
  have near : d < 257 :=
    Nat.lt_succ_of_le (Discv5.LogDistance.reference_le_256 (recordedTarget p s) (recordedRemote p s))
  have small := scalar_result_finite ⟨d, near⟩
  change scalarResult d = some _ at small
  cases run : scalarRun 48 (scalarStart d) with
  | none => simp [scalarResult, run] at small
  | some computed =>
    obtain ⟨destination, path⟩ := computed
    cases ar : destination.get .a0 with
    | none => simp [scalarResult, run, ar] at small
    | some packed =>
      cases cr : destination.get .a1 with
      | none => simp [scalarResult, run, ar, cr] at small
      | some count =>
        have start : ScalarCursor p s resumeState base (scalarStart d) :=
          ⟨resumePc, restoredFrame, sp, memory, starting_reads raw⟩
        obtain ⟨mid, replay, endCursor, finalOffset, length⟩ := scalar_replay entry start run
        have finished : mid.regs.get? .PC = some (base + 108#64) := by
          simpa only [scalarPC, finalOffset] using endCursor.pc
        obtain ⟨t, exit, frame, pc, x10, x11, stack, saved⟩ :=
          exit_lookup entry endCursor.loan finished endCursor.stack endCursor.memory
        let expected := reference (recordedTarget p s) (recordedRemote p s)
        have values : (packed, count) = expected := by
          simpa [scalarResult, run, ar, cr, expected, reference, d] using small
        have nativeValue : output t = (some packed, some count) :=
          Prod.ext (x10.trans (endCursor.reads .a0 packed ar)) (x11.trans (endCursor.reads .a1 count cr))
        refine ⟨t, ⟨entryTrace s base, childTrace, path.map (scalarEvent base) ++ exitTrace s base⟩,
          ⟨?_, ?_, ?_, frame, pc, stack, saved, ?_⟩⟩
        · exact ⟨child, resumeState, entry_path entry, entered_pc p s base, returned, resumePc,
            replay.append exit, pc⟩
        · change (entryTrace s base).length + childTrace.length + (_ ++ exitTrace s base).length ≤ 393
          rw [entry_trace_length, List.length_append, List.length_map, exit_trace_length]
          omega
        · exact nativeValue.trans (congrArg (fun (v : Address × Address) => (some v.1, some v.2)) values)
        · exact ⟨resumeState, path, rfl, returned, by simp [d, run], rfl⟩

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

end Discv5.LookupDistances.RISCV64
