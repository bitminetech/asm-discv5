import ImportedProofs.Discv5ChallengeNew.X86_64.HeaderReplay
import ImportedProofs.Discv5ChallengeNew.X86_64.Lookup

namespace Discv5.ChallengeNew.X86_64

open X86 Crypto.Baseline Crypto.X86_64
open Discv5.Reseed.X86_64 (read_word_congr)

private theorem node_offset (s : Cpu) (i : Nat) :
    nodeAddress s i = (tableLoan s).base + BitVec.ofNat 64 (i * NodeFind.slotSize) := rfl

private theorem node_nonzero {s : Cpu} {sha d a} {i : Nat} (entry : Entry s sha d a)
    (within : i < NodeFind.slotCount) : nodeAddress s i ≠ 0#64 := by
  have member : tableLoan s ∈ dataRegions s := by simp [dataRegions]
  have fit : i * NodeFind.slotSize < (tableLoan s).bytes := by
    change i < 442 at within
    change i * 448 < 442 * 448
    omega
  have eq := part_base (entry.dataValid _ member) fit
  intro empty
  rw [node_offset] at empty
  rw [empty] at eq
  have init : (tableLoan s).base ≠ 0#64 := entry.tableNonzero
  apply init
  apply BitVec.eq_of_toNat_eq
  change 0 = (tableLoan s).base.toNat + i * NodeFind.slotSize at eq
  change (tableLoan s).base.toNat = 0
  omega

private theorem sequenceLoan_inside {s : Cpu} {sha d a} {i j : Nat}
    (entry : Entry s sha d a) (within : i < NodeFind.slotCount) (byte : j < 8) :
    (scope s sha).shared (nodeAddress s i + 112#64 + BitVec.ofNat 64 j) := by
  have member : tableLoan s ∈ dataRegions s := by simp [dataRegions]
  rw [node_offset, BitVec.add_assoc, BitVec.add_assoc]
  change (scope s sha).shared ((tableLoan s).base + (BitVec.ofNat 64 (i * NodeFind.slotSize) +
    (BitVec.ofNat 64 112 + BitVec.ofNat 64 j)))
  simp only [← BitVec.ofNat_add]
  exact shared_data member (Crypto.ARM64.Imported.caller_region_contains_offset _
    (entry.dataValid _ member) _ (by
      change i < 442 at within
      change i * 448 + (112 + j) < 442 * 448
      omega))

theorem node_sequence_word {s : Cpu} {m : Mem} {sha d a} {i : Nat}
    (entry : Entry s sha d a) (frame : Frame s m) (within : i < NodeFind.slotCount) :
    m.readSize .q (nodeAddress s i + 112#64) = (input s).sequence i := by
  change m.readSize .q (nodeAddress s i + 112#64) = s.mem.readSize .q (nodeAddress s i + 112#64)
  apply read_word_congr
  intro j byte
  exact frame.shared entry (sequenceLoan_inside entry within byte)

private theorem atFound {s v : Cpu} {sha d a} (entry : Entry s sha d a)
    (phase : WrapperPlacement (s := s) sha v 183) :
    wrapperFrames s sha v (step testFound v) [atOffset s.rip 183 testFound []] ∧
      WrapperPlacement (s := s) sha (step testFound v) 186 := by
  have effect := step_testFound v phase.live
  unfold atOffset
  rw [← phase.pc]
  refine wrapper_no_data entry phase (by decide) (by decide) (by decide) (by decide +kernel)
    ⟨.bin .test .q (.reg .rax) (.reg .rax), rfl⟩ rfl ?_ ?_ ?_
  · rw [effect]; rfl
  · simpa [effect, Cpu.undefBit] using phase.live
  · rw [effect]
    simp [Flags.logic, Flags.fromResult]

def lookupEvents (s : Cpu) : List Event :=
  [atOffset s.rip 183 testFound [], atOffset s.rip 186 noRecord []] ++
  (matchedSlot s).toList.map (fun index =>
    atOffset s.rip 188 loadSequence [⟨false, nodeAddress s index + 112#64, 8⟩])

theorem lookup_replay {s v : Cpu} {sha d a} (entry : Entry s sha d a)
    (phase : WrapperPlacement (s := s) sha v 183)
    (address : v.regs.rax = ((matchedSlot s).map (nodeAddress s)).getD 0#64) :
    let result := lookupSequence v
    wrapperFrames s sha v result (lookupEvents s) ∧
      WrapperPlacement (s := s) sha result 192 ∧ result.regs.rax = knownSequence (input s) := by
  obtain ⟨test, atBranch⟩ := atFound entry phase
  let before := step testFound v
  let after := step noRecord before
  have effect := step_testFound v phase.live
  have predicate : Cc.e.eval before.flags = decide (v.regs.rax = 0#64) := by
    change Cc.e.eval (step testFound v).flags = _
    rw [effect]
    exact test_found_value _ _ _
  have target : before.rip + 2#64 + 4#64 = s.rip + 192#64 := by
    rw [atBranch.pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have executable := (child_call_continuation entry (by decide : 192 < extent)).1
  have conditional := step_jcc (s := before) (len := 2) .e 4#64 atBranch.live
    (fun _ => target.symm ▸ entry.canonicalBytes _ (.inl executable))
  have moved : after = {before with rip := if v.regs.rax = 0#64
      then s.rip + 192#64 else s.rip + 188#64} := by
    change step ⟨.jcc .e 4#64, 2⟩ before = _
    rw [conditional, predicate]
    have beforePC : before.rip = s.rip + 186#64 := atBranch.pc
    rw [beforePC]
    simp [BitVec.add_assoc]
  have branch := wrapper_step entry atBranch (by decide : 186 ∈ offsets)
    (by decide : 186 + noRecord.len ≤ extent) (by decide : 186 < extent)
    (by decide +kernel : fetchAt 186 = some noRecord)
    (Or.inl (.scalar ⟨.branch .e 4, rfl⟩)) (by rfl : Random.X86_64.accesses noRecord before = some [])
    (fun _ q => by obtain ⟨_, absent, _⟩ := q; exact (List.not_mem_nil absent).elim)
    (fun _ q => by obtain ⟨_, absent, _⟩ := q; exact (List.not_mem_nil absent).elim)
  have branchPath : wrapperFrames s sha before after [atOffset s.rip 186 noRecord []] := by
    simpa only [atOffset, ← atBranch.pc] using
      (show wrapperFrames s sha before after [(before.rip, noRecord, [])] from ⟨branch.1, branch.2.1⟩)
  cases chosen : matchedSlot s with
  | none =>
    have empty : v.regs.rax = 0#64 := by simpa [chosen] using address
    have unchanged : after.regs.rax = 0#64 := by
      rw [moved]
      change before.regs.rax = _
      simpa only [before, effect, Cpu.undefBit] using empty
    have path : lookupSequence v = after := by
      unfold lookupSequence
      simp only [Regs.get, empty, if_true]; rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [path]
      simpa only [lookupEvents, chosen, Option.toList_none, List.map_nil, List.append_nil] using test.append branchPath
    · rw [path]
      exact ⟨by simp [moved, empty], by simpa only [moved] using atBranch.live,
        by simpa only [moved] using atBranch.forward, branch.2.2⟩
    · simpa only [path, matched_sequence, chosen, Option.map_none, Option.getD_none] using unchanged
  | some index =>
    have bound := (NodeFind.reference_is_first _ _ _).mp chosen |>.1
    have selected : v.regs.rax = nodeAddress s index := by simpa [chosen] using address
    have loaded := node_nonzero entry bound
    have active : v.regs.rax ≠ 0#64 := selected.symm ▸ loaded
    have beforeLoad : WrapperPlacement (s := s) sha after 188 := by
      exact ⟨by simp [moved, active], by simpa only [moved] using atBranch.live,
        by simpa only [moved] using atBranch.forward, branch.2.2⟩
    have intended : after.regs.rax = nodeAddress s index := by
      rw [moved]
      change before.regs.rax = _
      simpa only [before, effect, Cpu.undefBit] using selected
    have report : Random.X86_64.accesses loadSequence after =
        some [⟨false, nodeAddress s index + 112#64, 8⟩] := by
      simp [Random.X86_64.accesses, Random.X86_64.selectSize, Hash.X86_64.accesses, loadSequence,
        loadWord, dataAccesses, operandAccess, Ea.addr, Ea.offset, Regs.get, intended, Size.bytes]
    have actual := step_loadWord after beforeLoad.live .rax .rax 112
    have load := wrapper_linear entry beforeLoad (by decide : 188 ∈ offsets)
      (by decide : 188 + loadSequence.len ≤ extent) (by decide : 188 < extent)
      (by decide +kernel : fetchAt 188 = some loadSequence)
      ⟨.mov .q (.reg .rax) (.mem {base := some .rax, disp := 112}), rfl⟩ report ?_ ?_
      (by rw [loadSequence, actual]; rfl) (by rw [loadSequence, actual]; exact beforeLoad.live)
      (by rw [loadSequence, actual])
    · have path : lookupSequence v = step loadSequence after := by
        unfold lookupSequence
        simp only [Regs.get, active, if_false]; rfl
      refine ⟨?_, path ▸ load.2, ?_⟩
      · rw [path]
        simpa only [lookupEvents, chosen, Option.toList_some, List.map_cons, List.map_nil, atOffset,
          ← beforeLoad.pc] using (test.append branchPath).append load.1
      rw [path, loadSequence, actual]
      change after.mem.readSize .q (after.regs.rax + 112#64) = _
      rw [intended, node_sequence_word entry beforeLoad.frame bound, matched_sequence, chosen]
      rfl
    · rintro p ⟨access, present, _, j, width, rfl⟩
      have eq := List.mem_singleton.mp present
      subst access
      exact .inl (sequenceLoan_inside entry bound width)
    · rintro p ⟨access, present, mark, _⟩
      have eq := List.mem_singleton.mp present
      subst access
      cases mark

end Discv5.ChallengeNew.X86_64
