import ImportedProofs.Discv5HashARM64.Completed

namespace Discv5.Hash.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.Baseline

def wrapperRegion (base : Address) : Region := ⟨base, 132⟩

def wrapperScope (base copy sha keccak : Address) (s : State) : BorrowScope where
  shared p := (wrapperRegion base).Contains p ∨ (copyCode copy).Contains p ∨
    (callerImage sha).Contains p ∨ (keccakImage keccak).Contains p ∨ (sourceRegion s).Contains p
  exclusive p := (stackOwned s).Contains p ∨ (digestRegion s).Contains p

private theorem stack_offset {s : State} (entry : StackEntry s) (below off width : Nat)
    (belowFits : below ≤ 848) (fits : off + width ≤ below) (i : Nat) (present : i < width) :
    (stackOwned s).Contains ((s.sp - BitVec.ofNat 64 below) + BitVec.ofNat 64 (off+i)) := by
  obtain ⟨valid, owned⟩ := stack_spot entry below below belowFits (by omega)
  apply owned
  exact caller_region_contains_offset _ valid _ (by change off+i < below; omega)

def StackData (s : State) (event : InstructionObservation) : Prop :=
  ∀ item ∈ event.accesses, ∀ i < item.bytes,
    (stackOwned s).Contains (item.address + BitVec.ofNat 64 i)

private theorem no_stack_data {s : State} {p q a b : Address} :
    StackData s (observation p q a b) := by
  intro item present
  cases present

private theorem stack_data_pair {s : State} (entry : StackEntry s)
    {p q a b : Address} (below off : Nat) (belowFits : below ≤ 848) (fits : off+16 ≤ below)
    (write : Bool) :
    StackData s (observation p q a b (pairAccess write
      ((s.sp - BitVec.ofNat 64 below) + BitVec.ofNat 64 off))) := by
  intro item found i offset
  simp only [observation, pairAccess, List.mem_cons, List.not_mem_nil, or_false] at found
  rcases found with rfl | rfl
  · rw [show (⟨write, s.sp - BitVec.ofNat 64 below + BitVec.ofNat 64 off, 8⟩ : DataAccess).address = _ from rfl]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact stack_offset entry below off 16 belowFits fits i (by change i < 8 at offset; omega)
  · change (stackOwned s).Contains
      (s.sp - BitVec.ofNat 64 below + BitVec.ofNat 64 off + 8#64 + BitVec.ofNat 64 i)
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    rw [← Nat.add_assoc]
    exact stack_offset entry below (off+8) 8 belowFits (by omega) i offset

private theorem stack_data_single {s : State} (entry : StackEntry s)
    {p q a b : Address} (below off : Nat) (belowFits : below ≤ 848) (fits : off+8 ≤ below) :
    StackData s (observation p q a b [⟨true, (s.sp - BitVec.ofNat 64 below) + BitVec.ofNat 64 off, 8⟩]) := by
  intro item found i offset
  have eq := List.mem_singleton.mp found
  subst item
  change (stackOwned s).Contains ((s.sp - BitVec.ofNat 64 below) + BitVec.ofNat 64 off + BitVec.ofNat 64 i)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact stack_offset entry below off 8 belowFits fits i offset

private theorem save_data {s : State} (entry : StackEntry s) (base : Address) {event : InstructionObservation}
    (present : event ∈ saveTrace base s.sp 96#64) : StackData s event := by
  simp only [saveTrace, List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with h | h | h | h | h | h | h <;> subst event
  · simpa only [BitVec.add_zero] using stack_data_pair entry (p := base) (q := base + 4#64)
      (a := s.sp) (b := s.sp - 96#64) 96 0 (by decide) (by decide) true
  · exact no_stack_data
  · exact stack_data_pair entry 96 16 (by decide) (by decide) true
  · exact stack_data_pair entry 96 32 (by decide) (by decide) true
  · exact stack_data_pair entry 96 48 (by decide) (by decide) true
  · exact stack_data_pair entry 96 64 (by decide) (by decide) true
  · exact stack_data_pair entry 96 80 (by decide) (by decide) true

private theorem prepare_data {s : State} (entry : StackEntry s) (base : Address) {event : InstructionObservation}
    (present : event ∈ prepareTrace base (stackInputAddress s)) : StackData s event := by
  simp only [prepareTrace, List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with h | h | h | h | h | h | h | h | h | h <;> subst event
  all_goals first | exact no_stack_data | skip
  · simpa only [BitVec.add_zero] using stack_data_single entry
      (p := base + 12#64) (q := base + 12#64 + 4#64) (a := stackInputAddress s) (b := stackInputAddress s)
      432 0 (by decide) (by decide)
  · exact stack_data_single entry 432 8 (by decide) (by decide)
  · exact stack_data_single entry 432 16 (by decide) (by decide)

theorem entered_stack_data {s : State} (entry : StackEntry s) (base copy : Address) {event : InstructionObservation}
    (present : event ∈ enterTrace base copy s) : StackData s event := by
  simp only [enterTrace, prefixTrace, List.mem_append, List.mem_singleton] at present
  rcases present with ((saves | spill) | prepare) | branch
  · exact save_data entry base saves
  · subst event
    exact no_stack_data
  · exact prepare_data entry _ prepare
  · subst event
    exact no_stack_data

theorem dispatched_stack_data {s : State} (base sha keccak : Address) {event : InstructionObservation}
    (present : event ∈ dispatchTrace base sha keccak s) : StackData s event := by
  simp only [dispatchTrace, selectorTrace, List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with h | h | h | h <;> subst event <;> exact no_stack_data

theorem returned_stack_data {s : State} (entry : StackEntry s) (base : Address) {event : InstructionObservation}
    (present : event ∈ exitTrace base s) : StackData s event := by
  have tail {event : InstructionObservation}
      (seen : event ∈ returnTrace (base + 100#64) (stackInputAddress s) (s.readReg64 .lr)) : StackData s event := by
    simp only [returnTrace, saved_address, List.mem_cons, List.not_mem_nil, or_false] at seen
    rcases seen with h | h | h | h | h | h | h | h <;> subst event
    all_goals first | exact no_stack_data | skip
    · exact stack_data_pair entry 96 80 (by decide) (by decide) false
    · exact stack_data_pair entry 96 64 (by decide) (by decide) false
    · exact stack_data_pair entry 96 48 (by decide) (by decide) false
    · exact stack_data_pair entry 96 32 (by decide) (by decide) false
    · exact stack_data_pair entry 96 16 (by decide) (by decide) false
    · let p := base + 100#64 + 24#64
      simpa only [BitVec.add_zero] using stack_data_pair entry (p := p) (q := base + 100#64 + 28#64)
        (a := savedArea s) (b := savedArea s + 96#64) 96 0 (by decide) (by decide) false
  by_cases mode : selector s = 0#64
  · simp only [exitTrace, if_pos mode, List.mem_cons] at present
    rcases present with h | h
    · subst event
      exact no_stack_data
    · exact tail h
  · exact tail (by simpa only [exitTrace, if_neg mode] using present)

private theorem code_offset {base p : Address} (valid : (wrapperRegion base).Valid)
    (off : Nat) (fit : off+4 ≤ 132) (wherePC : p = base + BitVec.ofNat 64 off) :
    ∀ i < 4, (wrapperRegion base).Contains (p + BitVec.ofNat 64 i) := by
  intro i small
  rw [wherePC, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ valid _ (by change off+i < 132; omega)

private theorem entered_pc (base copy : Address) (s : State) :
    (enterTrace base copy s).map InstructionObservation.pc =
      (List.range 19).map (fun i => base + BitVec.ofNat 64 (4*i)) := by
  simp only [enterTrace, prefixTrace, saveTrace, prepareTrace, List.map_append, List.map_cons,
    List.map_nil, observation, linear, BitVec.add_assoc]
  rw [show List.range 19 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] by decide]
  simp only [List.map_cons, List.map_nil, show base + BitVec.ofNat 64 (4*0) = base by simp]
  rfl

private theorem dispatched_pc (base sha keccak : Address) (s : State) :
    (dispatchTrace base sha keccak s).map InstructionObservation.pc =
      [base+76#64, base+80#64, base+84#64, if selector s = 0#64 then base+88#64 else base+96#64] := by
  by_cases mode : selector s = 0#64 <;>
    simp only [dispatchTrace, selectorTrace, mode, if_true, if_false, List.map_cons, List.map_nil,
      linear, observation, BitVec.add_assoc] <;> rfl

private theorem returned_pc (base : Address) (s : State) :
    (exitTrace base s).map InstructionObservation.pc =
      (if selector s = 0#64 then [base+92#64] else []) ++
      ((List.range 8).map (fun i => base + BitVec.ofNat 64 (100+4*i))) := by
  by_cases mode : selector s = 0#64 <;>
    simp only [exitTrace, returnTrace, mode, if_true, if_false, List.map_cons, List.map_nil, linear,
      observation, BitVec.add_assoc] <;> rfl

theorem local_call_access {base copy sha keccak : Address} {calls : CallWords} {s : State}
    (entry : Entry base copy sha keccak calls s) (event : InstructionObservation)
    (present : event ∈ enterTrace base copy s ∨ event ∈ dispatchTrace base sha keccak s ∨ event ∈ exitTrace base s) :
    CallAccess (wrapperScope base copy sha keccak s) (observedAccessEvent event) := by
  have ⟨_, fits, _⟩ := codeLoaded_iff.mp entry.raw.wrapperLoaded
  have valid : (wrapperRegion base).Valid := by simpa only [wrapper_bytes, wrapperRegion, show (program base calls).base = base from rfl] using fits
  have data : StackData s event := by
    rcases present with h | h | h
    · exact entered_stack_data entry.raw.stack _ _ h
    · exact dispatched_stack_data _ _ _ h
    · exact returned_stack_data entry.raw.stack _ h
  have code : ∀ i < 4, (wrapperRegion base).Contains (event.pc + BitVec.ofNat 64 i) := by
    rcases present with h | h | h
    · have there := List.mem_map_of_mem (f := InstructionObservation.pc) h
      rw [entered_pc] at there
      obtain ⟨i, fit, eq⟩ := List.mem_map.mp there
      have limit := List.mem_range.mp fit
      exact code_offset valid (4*i) (by omega) eq.symm
    · have there := List.mem_map_of_mem (f := InstructionObservation.pc) h
      rw [dispatched_pc] at there
      simp only [List.mem_cons, List.not_mem_nil, or_false] at there
      rcases there with pc | pc | pc | pc
      · exact code_offset valid 76 (by decide) pc
      · exact code_offset valid 80 (by decide) pc
      · exact code_offset valid 84 (by decide) pc
      · by_cases choose : selector s = 0#64
        · exact code_offset valid 88 (by decide) (by simpa only [if_pos choose] using pc)
        · exact code_offset valid 96 (by decide) (by simpa only [if_neg choose] using pc)
    · have there := List.mem_map_of_mem (f := InstructionObservation.pc) h
      rw [returned_pc, List.mem_append] at there
      rcases there with jump | restores
      · by_cases choose : selector s = 0#64
        · rw [if_pos choose, List.mem_singleton] at jump
          exact code_offset valid 92 (by decide) jump
        · simp [choose] at jump
      · obtain ⟨i, fit, eq⟩ := List.mem_map.mp restores
        have limit := List.mem_range.mp fit
        exact code_offset valid (100+4*i) (by omega) eq.symm
  refine ⟨?_, ?_, fun _ h => h, fun _ h => h⟩
  · intro p read
    rcases read with ⟨i, fit, rfl⟩ | ⟨a, seen, _, i, fit, rfl⟩
    · exact .inl (.inl (code i fit))
    · exact .inr (.inl (data a seen i fit))
  · intro p write
    obtain ⟨a, seen, _, i, fit, rfl⟩ := write
    exact .inl (data a seen i fit)

end Discv5.Hash.ARM64
