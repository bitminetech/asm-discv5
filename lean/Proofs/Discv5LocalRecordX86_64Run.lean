import Proofs.Discv5LocalRecordX86_64Result

namespace Discv5.LocalRecord.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress spill_one_less spills)

set_option Elab.async false
set_option maxRecDepth 8500
set_option maxHeartbeats 2500000

def cleared (s : Cpu) : Cpu :=
  let u := copiedState s
  {arithmeticAt u .rax 0 (sitePC s.rip 23) (Flags.logic .d 0 (u.oracle.bits u.oracle.cursor) u.flags) with
    oracle := {u.oracle with cursor := u.oracle.cursor + 1}}

theorem clear_status {g : Grants} {s : Cpu} (entry : Entry g s) (fits : Fits s) :
    Replay s.rip (continuation s) (copiedState s) [plain s 22] (cleared s) := by
  have base : (copiedState s).rip = sitePC s.rip 22 := copy_return_address s
  have frame := copied_frame entry fits
  apply run_site (u := copiedState s) entry frame 22 entry.running base
  · change step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ (copiedState s) = _
    rw [step_xor_reg_reg (s := copiedState s) (len := 2) .d .rax .rax entry.running, base, adjacent _ 22 23 2 rfl,
      BitVec.xor_self]
    rfl
  · change (⟨(copiedState s).rip, 2, none, none⟩ : Access) = _
    rw [base]
    rfl

private theorem returned_keeps (s u : Cpu) : Nonvolatile s (returned s u) := by
  intro r member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem return_rsp (s u : Cpu) : (returned s u).regs.rsp = s.regs.rsp + 8#64 := rfl

def shortTrace (s : Cpu) : Transcript := ⟨capacityTrace s ++ returnTrace s, [], []⟩

def beforeCopyTrace (s : Cpu) : List Access := capacityTrace s ++ payloadTrace s

def afterCopyTrace (s : Cpu) : List Access := plain s 22 :: returnTrace s

def successTrace (s : Cpu) : Transcript := ⟨beforeCopyTrace s, copyTrace s, afterCopyTrace s⟩

def expectedTrace (s : Cpu) : Transcript := if Fits s then successTrace s else shortTrace s

theorem capacity_trace_bound (s : Cpu) : (capacityTrace s).length ≤ 16 := by
  unfold capacityTrace compareTrace
  rw [List.length_append]
  have length : (headerTrace s).length = 14 := rfl
  rw [length]
  split
  · exact (by decide : 14 + 0 ≤ 16)
  · exact (by decide : 14 + 2 ≤ 16)

theorem reject_ready {g : Grants} {s : Cpu} (entry : Entry g s) : ReturnReady s (shortReturn s) := by
  unfold shortReturn
  by_cases shorter : bufferSize s < headerSize
  · rw [if_pos shorter]
    exact ⟨rfl, entry.running, rfl, private_frame entry 6 (by decide), fun i hi => saved_spill entry 6 (by decide) hi⟩
  · rw [if_neg shorter]
    exact ⟨rfl, entry.running, rfl, private_frame entry 6 (by decide), fun i hi => saved_spill entry 6 (by decide) hi⟩

theorem enough_ready {g : Grants} {s : Cpu} (entry : Entry g s) (fits : Fits s) :
    ReturnReady s (cleared s) := by
  refine ⟨rfl, entry.running, ?_, copied_frame entry fits, fun i hi => copy_stack_saved entry fits hi⟩
  change spillAddress s 8 + 8#64 = spillAddress s 7
  rw [← spill_one_less s 7, BitVec.sub_add_cancel]

theorem successful_run {g : Grants} {s : Cpu} (checked : CheckedCopy) (entry : Entry g s) (fits : Fits s) :
    let t := returned s (cleared s)
    Completed s t (successTrace s) ∧ (successTrace s).length ≤ 335 ∧ Result s t ∧ AuthorityFrame s t.mem ∧
      t.ms = none ∧ t.rip = continuation s ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧ Nonvolatile s t ∧
      keptEffects t = keptEffects s ∧ t.oracle.bits = s.oracle.bits := by
  let t := returned s (cleared s)
  obtain ⟨copied, bound⟩ := copy_finished checked entry fits
  have before := (fits_replay entry fits).append (enter_copy entry fits)
  have after := (clear_status entry fits).append (return_path entry (enough_ready entry fits))
  refine ⟨.copied before rfl (copy_return_address s) copied after rfl, ?_,
    emitted_result entry fits rfl rfl, copied_frame entry fits, entry.running, rfl, rfl,
    returned_keeps s _, ?_, rfl⟩
  · have cap := capacity_trace_bound s
    have count : originSize s ≤ 300 := entry.countFits
    unfold successTrace Transcript.length Transcript.body beforeCopyTrace
    simp only [List.length_append]
    change (capacityTrace s).length + 6 + 9 + (copyTrace s).length ≤ 335
    omega
  · exact rfl

private theorem reject_values (s : Cpu) :
    (shortReturn s).regs.rax = 1 ∧ (shortReturn s).mem = spills s 6 ∧
      keptEffects (shortReturn s) = keptEffects s ∧ (shortReturn s).oracle.bits = s.oracle.bits := by
  unfold shortReturn
  by_cases shorter : bufferSize s < headerSize <;> simp only [shorter, if_true, if_false] <;>
    exact ⟨rfl, rfl, rfl, rfl⟩

private theorem returned_rax (s u : Cpu) : (returned s u).regs.rax = u.regs.rax := by
  change (restoredRegisters s.regs 6 (gapRemoved s u).regs).rax = u.regs.rax
  exact (restored_only_spills s.regs (gapRemoved s u).regs 6).2

private theorem return_length (s : Cpu) : (shortTrace s).length ≤ 335 := by
  have cap := capacity_trace_bound s
  unfold shortTrace Transcript.length Transcript.body
  simp only [List.append_nil, List.length_append]
  change (capacityTrace s).length + 8 + 0 ≤ 335
  omega

private theorem returned_mode (s u : Cpu) :
    (returned s u).mem = u.mem ∧ (returned s u).rip = continuation s ∧
      keptEffects (returned s u) = keptEffects u ∧ (returned s u).oracle.bits = u.oracle.bits := by
  simp only [returned, popState, gapRemoved, registerAt, arithmeticAt, keptEffects, Flags.add,
    Flags.fromResult, and_self]

attribute [local irreducible] shortReturn

theorem unsuccessful_run {g : Grants} {s : Cpu} (entry : Entry g s) (fits : ¬Fits s) :
    ∃ t, Completed s t (shortTrace s) ∧ (shortTrace s).length ≤ 335 ∧ Result s t ∧ AuthorityFrame s t.mem ∧
      t.ms = none ∧ t.rip = continuation s ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧ Nonvolatile s t ∧
      keptEffects t = keptEffects s ∧ t.oracle.bits = s.oracle.bits := by
  let u := shortReturn s
  let t := returned s u
  have ready : ReturnReady s u := reject_ready entry
  have path := (short_replay entry fits).append (return_path entry ready)
  obtain ⟨rax, spills, ctrl, symbols⟩ := reject_values s
  obtain ⟨mem, ip, effects, oracle⟩ := returned_mode s u
  have result : Result s t := short_result entry fits ((returned_rax s u).trans rax) (mem.trans spills)
  have live : t.ms = none := (pop_state_live s u 6).trans ready.live
  have frame : AuthorityFrame s t.mem := mem.symm ▸ ready.authority
  have terminal : Completed s t (shortTrace s) := .short path ip
  exact ⟨t, terminal, return_length s, result, frame, live, ip, return_rsp s u,
    returned_keeps s u, effects.trans ctrl, oracle.trans symbols⟩

theorem run {g : Grants} {s : Cpu} (checked : CheckedCopy) (entry : Entry g s) :
    ∃ t, Completed s t (expectedTrace s) ∧ (expectedTrace s).length ≤ 335 ∧ Result s t ∧ AuthorityFrame s t.mem ∧
      t.ms = none ∧ t.rip = continuation s ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧ Nonvolatile s t ∧
      keptEffects t = keptEffects s ∧ t.oracle.bits = s.oracle.bits := by
  unfold expectedTrace
  by_cases fits : Fits s
  · rw [if_pos fits]
    exact ⟨_, successful_run checked entry fits⟩
  · rw [if_neg fits]
    exact unsuccessful_run entry fits

end Discv5.LocalRecord.X86_64
