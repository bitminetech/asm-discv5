import Proofs.Discv5IPFitsX86_64ScanGrants
import Proofs.Discv5IPFitsX86_64Finish

namespace Discv5.IPFits.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress return_effect)
set_option maxRecDepth 6500

theorem pop_event_grant {g : Grants} {s : Cpu} (entry : Entry g s) (n : Nat) (fits : n < 6) :
    Granted g s ⟨s.rip + BitVec.ofNat 64 offsets[74+n]!, if n < 4 then 2 else 1,
      some (spillAddress s (6-n), 8), none⟩ := by
  have code : CodeGrant g s (s.rip + BitVec.ofNat 64 offsets[74+n]!) (if n < 4 then 2 else 1) := by
    have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact caller_code_grant entry 74
    · exact caller_code_grant entry 75
    · exact caller_code_grant entry 76
    · exact caller_code_grant entry 77
    · exact caller_code_grant entry 78
    · exact caller_code_grant entry 79
  refine ⟨code, ?_, ?_⟩
  · intro p width same
    simp only [Option.some.injEq, Prod.mk.injEq] at same
    obtain ⟨rfl, rfl⟩ := same.symm
    apply read_grant entry
    right; right; right; right; left
    intro j fit
    exact spill_slot entry (by omega) (by omega) fit
  · simp

theorem pop_trace_granted {g : Grants} {s : Cpu} (entry : Entry g s) :
    ∀ e ∈ popEvents s 6, Granted g s e := by
  intro event member
  simp only [popEvents, List.nil_append, List.mem_append, List.mem_singleton, or_assoc] at member
  rcases member with h | h | h | h | h | h <;> subst event
  · exact pop_event_grant entry 0 (by decide)
  · exact pop_event_grant entry 1 (by decide)
  · exact pop_event_grant entry 2 (by decide)
  · exact pop_event_grant entry 3 (by decide)
  · exact pop_event_grant entry 4 (by decide)
  · exact pop_event_grant entry 5 (by decide)

theorem return_event_grant {g : Grants} {s : Cpu} (entry : Entry g s) :
    Granted g s ⟨sitePC s.rip 80, 1, some (s.regs.rsp, 8), none⟩ := by
  refine ⟨caller_code_grant entry 80, ?_, ?_⟩
  · intro p width same
    simp only [Option.some.injEq, Prod.mk.injEq] at same
    obtain ⟨rfl, rfl⟩ := same.symm
    apply read_grant entry
    right; right; right; right; right
    intro j fit
    exact Discv5.Bucket.X86_64.offset_in entry.returnSlotValid fit
  · simp

theorem finish_granted {g : Grants} {initial s : Cpu} (entry : Entry g initial) (cursor : Cursor initial 73 s) :
    ∃ trace, Replay initial.rip (returnPC initial) s trace (finishState initial s) ∧
      trace.length = 8 ∧ restoredRegisters initial (finishState initial s) ∧
      (finishState initial s).regs.rsp = initial.regs.rsp + 8#64 ∧
      (finishState initial s).regs.rax = s.regs.rax ∧ stableBytes initial (finishState initial s) ∧
      (finishState initial s).ms = none ∧ ∀ event ∈ trace, Granted g initial event := by
  obtain ⟨trace, run, length, regs, sp, result, stable, running⟩ := finish entry cursor
  let c := afterPop initial s 6
  have position : c.rip = sitePC initial.rip 80 := afterPop_pc _ _ _
  have stackPointer : c.regs.rsp = initial.regs.rsp := by
    change spillAddress initial 0 = _
    simp [spillAddress]
  have mem := afterPop_memory initial s 6
  have live := (afterPop_live initial s 6).trans cursor.live
  have target : Discv5.Bucket.X86_64.continuation c = returnPC initial := by
    change c.mem.readSize .q c.regs.rsp = _
    rw [mem, stackPointer]
    exact caller_return_word entry cursor.memory
  have native : step (instructionAt 80) c = finishState initial s := by
    rw [show instructionAt 80 = ⟨.ret, 1⟩ from rfl,
      return_effect _ live (target.symm ▸ entry.returnCanonical), target, stackPointer]
    rfl
  have returned := retire_caller entry 80 (mem.symm ▸ cursor.loaded entry) live position native
  have candidate := (adjust_execution entry cursor).append ((pops entry cursor 6 (by decide)).append returned)
  have traceEq := (run.same_length candidate (by simpa only [List.length_append, List.length_cons, List.length_nil, popEvents] using length)).2
  refine ⟨trace, run, length, regs, sp, result, stable, running, ?_⟩
  rw [traceEq]
  intro event member
  simp only [List.mem_append, List.mem_singleton] at member
  rcases member with h | h | h
  · exact h ▸ no_data_grant entry 73
  · exact pop_trace_granted entry event h
  · subst event
    change Granted g initial ⟨c.rip, 1, some (c.regs.rsp, 8), none⟩
    rw [position, stackPointer]
    exact return_event_grant entry

end Discv5.IPFits.X86_64
