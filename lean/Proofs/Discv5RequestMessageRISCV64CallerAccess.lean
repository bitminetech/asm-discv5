import Proofs.Discv5RequestMessageRISCV64Access
import Proofs.Discv5RequestMessageRISCV64BuildPayload
import Proofs.Discv5RequestMessageRISCV64Return

namespace Discv5.RequestMessage.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)

set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

private theorem spills_granted {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (count : Nat) (fit : count ≤ 13) :
    TraceGranted p s base (spillsTrace s base count fit) := by
  induction count with
  | zero =>
    intro ev seen
    have eq : ev = event base 0 := List.mem_singleton.mp seen
    subst ev
    exact event_granted entry 0 trivial
  | succ n ih =>
    have previous := ih (by omega)
    change TraceGranted p s base (spillsTrace s base n _ ++ [event base ⟨n + 1, by omega⟩ (spillSlot s n)])
    apply TraceGranted.append previous
    intro ev seen
    have eq : ev = event base ⟨n + 1, by omega⟩ (spillSlot s n) := List.mem_singleton.mp seen
    subst ev
    apply event_granted entry
    have ⟨_, _, kind⟩ := spill_opcode n (by omega) ⟨n + 1, by omega⟩ rfl
    unfold BodyData
    rw [kind]
    exact ⟨stack s, by simp [owned], (spill_slot entry n (by omega)).1⟩

theorem prefix_granted {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    TraceGranted p s base (prefixTrace s base) := by
  unfold prefixTrace
  apply TraceGranted.append (spills_granted entry 13 (by decide))
  intro ev seen
  simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact event_granted entry 14 trivial
  · exact event_granted entry 15 trivial
  · exact event_granted entry 16 trivial
  · exact event_granted entry 17 trivial
  · exact event_granted entry 18 trivial
  · exact event_granted entry 19 trivial
  · apply event_granted entry 20
    have span := regionSpan (temporary_valid entry) (offset := 0) (width := 1) (by change 1 ≤ 37; decide)
    exact ⟨temporary s, by simp [owned], by simpa only [temporary, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using span⟩
  · exact event_granted entry 21 trivial
  · exact event_granted entry 22 ⟨requestLoan s, by simp [ReadLoans, inputs], request_span entry (by decide)⟩
  · exact event_granted entry 23 trivial

theorem exit_granted {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    TraceGranted p s base (exitTrace s base) := by
  unfold exitTrace
  apply TraceGranted.append
  · intro e inRestores
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp inRestores
    have fit := i.isLt
    let index : Fin 71 := ⟨56 + i, by omega⟩
    obtain ⟨off, _, kind⟩ := restore_opcode i fit index rfl
    have pc : sitePC base index = restorePC base i := by rw [sitePC, off]; rfl
    have granted : BodyData p s (siteAt index) (spillSlot s i) := by
      unfold BodyData
      rw [kind]
      exact ⟨stack s, by simp [ReadLoans], (spill_slot entry i fit).1⟩
    simpa only [pc] using event_granted entry index granted
  · intro e seen
    simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
    rcases seen with rfl | rfl
    · exact event_granted entry 69 trivial
    · exact event_granted entry 70 trivial

theorem dispatch_granted {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    TraceGranted p s base (dispatchTrace s base) := by
  intro ev seen
  simp only [dispatchTrace, List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with rfl | rfl | rfl | rfl
  · exact event_granted entry 25 trivial
  · exact event_granted entry 26 ⟨requestLoan s, by simp [ReadLoans, inputs], request_span entry (by decide)⟩
  · exact event_granted entry 27 trivial
  · exact event_granted entry 28 trivial

theorem ping_inputs_granted {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    TraceGranted p s base (pingArgumentsTrace p s base ++ [callEvent base 32]) := by
  intro ev seen
  simp only [pingArgumentsTrace, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with rfl | rfl | rfl | rfl
  · exact event_granted entry 29 trivial
  · exact event_granted entry 30 ⟨stateLoan s, by simp [ReadLoans, inputs], scratch_slot entry⟩
  · exact event_granted entry 31 ⟨sequenceLoan p s, by simp [ReadLoans, inputs], sequence_slot entry⟩
  · exact event_granted entry 32 trivial

theorem ping_wrap_granted {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    TraceGranted p s base [event base 33, event base 34, event base 35] := by
  intro ev seen
  simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with rfl | rfl | rfl
  · exact event_granted entry 33 trivial
  · exact event_granted entry 34 trivial
  · exact event_granted entry 35 trivial

theorem findnode_prepare_granted {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    TraceGranted p s base [event base 36, event base 37, event base 38] := by
  intro ev seen
  simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with rfl | rfl | rfl
  · exact event_granted entry 36 trivial
  · exact event_granted entry 37 trivial
  · exact event_granted entry 38 trivial

theorem findnode_condition_granted {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    TraceGranted p s base (distanceConditionTrace s base) := by
  intro ev seen
  simp only [distanceConditionTrace, List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with rfl | rfl
  · exact event_granted entry 39 ⟨requestLoan s, by simp [ReadLoans, inputs], request_span entry (by decide)⟩
  · exact event_granted entry 40 trivial

theorem findnode_end_granted {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    TraceGranted p s base
      [event base 49, event base 50, event base 51 (source s + 9#64), event base 52, event base 53] := by
  intro ev seen
  simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with rfl | rfl | rfl | rfl | rfl
  · exact event_granted entry 49 trivial
  · exact event_granted entry 50 trivial
  · exact event_granted entry 51 ⟨temporary s, by simp [owned],
      regionSpan (temporary_valid entry) (offset := 9) (width := 1) (by change 10 ≤ 37; decide)⟩
  · exact event_granted entry 52 trivial
  · exact event_granted entry 53 trivial

theorem distance_args_granted {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (n : Nat) (within : n < 3) : TraceGranted p s base (distanceArgsTrace s base n ++ [callEvent base 45]) := by
  intro ev seen
  simp only [distanceArgsTrace, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with rfl | rfl | rfl | rfl | rfl
  · exact event_granted entry 41 trivial
  · exact event_granted entry 42 trivial
  · exact event_granted entry 43 ⟨requestLoan s, by simp [ReadLoans, inputs], request_span entry (by omega)⟩
  · exact event_granted entry 44 trivial
  · exact event_granted entry 45 trivial

theorem distance_wrap_granted {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    TraceGranted p s base [event base 46, event base 47, event base 48] := by
  intro ev seen
  simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with rfl | rfl | rfl
  · exact event_granted entry 46 trivial
  · exact event_granted entry 47 trivial
  · exact event_granted entry 48 trivial

private theorem loop_granted {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (small : distanceCount p s ≤ 3) (scalar : ∀ i < distanceCount p s, TraceGranted p s base (distanceScalarTrace p s base i))
    (n remaining : Nat) (ready : n + remaining = distanceCount p s) :
    TraceGranted p s base (distanceLoopTrace p s base n remaining) := by
  induction remaining generalizing n with
  | zero => exact findnode_condition_granted entry
  | succ rest ih =>
    have lt : n < distanceCount p s := by omega
    have round : TraceGranted p s base (distanceRoundTrace p s base n) := by
      unfold distanceRoundTrace
      exact (distance_args_granted entry n (by omega)).append ((scalar n lt).append (distance_wrap_granted entry))
    exact ((findnode_condition_granted entry).append round).append (ih (n + 1) (by omega))

theorem local_granted {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (scalar : ScalarCallsGranted p s base) : TraceGranted p s base (localPayloadTrace p s base) := by
  unfold localPayloadTrace
  apply TraceGranted.append (dispatch_granted entry)
  by_cases ping : requestType p s = 1#8
  · simp only [ScalarCallsGranted, ping, if_true] at scalar ⊢
    exact (ping_inputs_granted entry).append (scalar.append (ping_wrap_granted entry))
  · simp only [ScalarCallsGranted, ping, if_false] at scalar ⊢
    exact (findnode_prepare_granted entry).append
      ((loop_granted entry (entry.distanceFits ping) scalar 0 (distanceCount p s) (Nat.zero_add _)).append
        (findnode_end_granted entry))

end Discv5.RequestMessage.RISCV64
