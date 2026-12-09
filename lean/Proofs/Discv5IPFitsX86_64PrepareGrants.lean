import Proofs.Discv5IPFitsX86_64Grants
import Proofs.Discv5IPFitsX86_64Prepare

namespace Discv5.IPFits.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in read_write_word)
set_option maxRecDepth 6500
set_option maxHeartbeats 1800000

theorem prepare_trace_granted {g : Grants} {initial : Cpu} (entry : Entry g initial) :
    ∃ s trace, Replay initial.rip (returnPC initial) initial trace s ∧ Cursor initial 13 s ∧
      Arguments initial s ∧ s.regs.rax = stateBase initial ∧ s.flags.df = initial.flags.df ∧ trace.length = 13 ∧
      ∀ event ∈ trace, Granted g initial event := by
  let first := afterStack initial
  obtain ⟨arg0, c8⟩ := (start_cursor entry).moveReg (j := 8) entry .r15 .rdi 3 (by decide) rfl rfl
  let a := moveValue first .r15 first.regs.rdi (sitePC initial.rip 8)
  obtain ⟨arg1, c9⟩ := c8.moveReg (j := 9) entry .rbx .rsi 3 (by decide) rfl rfl
  let b := moveValue a .rbx a.regs.rsi (sitePC initial.rip 9)
  obtain ⟨arg2, c10⟩ := c9.moveReg (j := 10) entry .rbp .rdx 3 (by decide) rfl rfl
  let c := moveValue b .rbp b.regs.rdx (sitePC initial.rip 10)
  obtain ⟨arg3, c11⟩ := c10.moveReg (j := 11) entry .r12 .rcx 3 (by decide) rfl rfl
  let d := moveValue c .r12 c.regs.rcx (sitePC initial.rip 11)
  have ptr : ({base := some .r15, disp := 8} : Ea).addr d (d.rip + 4#64) = context initial := by
    change initial.regs.rdi + 0#64 + 8#64 = _
    rw [BitVec.add_zero]
    rfl
  obtain ⟨read, c12⟩ := c11.loadWord (j := 12) entry .rax {base := some .r15, disp := 8}
    (context initial) 4 (by decide) rfl ptr rfl rfl
  let e := moveValue d .rax (d.mem.readSize .q (context initial)) (sitePC initial.rip 12)
  have at12 : Cursor initial 12 e := c12
  have addr : ({base := some .rsp, disp := 24} : Ea).addr e (e.rip + 5#64) = scratchWord initial 24 := by
    change e.regs.rsp + 0#64 + 24#64 = _
    rw [BitVec.add_zero, at12.sp]
    rfl
  obtain ⟨store, c13⟩ := at12.storeReg (j := 13) entry .rax {base := some .rsp, disp := 24}
    (scratchWord initial 24) 5 rfl addr rfl rfl (workWord (off := 24) entry (by decide))
  let f := {e with mem := e.mem.writeSize .q (scratchWord initial 24) e.regs.rax, rip := sitePC initial.rip 13}
  have actual : e.regs.rax = stateBase initial := context_unchanged entry c11.memory
  have stored : f.mem.readSize .q (scratchWord initial 24) = stateBase initial :=
    (read_write_word _ _ _).trans actual
  have g0 : Granted g initial (observe first (instructionAt 7)) := by
    change Granted g initial ⟨sitePC initial.rip 7, 3, none, none⟩
    exact no_data_grant entry 7
  have g1 : Granted g initial (observe a (instructionAt 8)) := by
    change Granted g initial ⟨sitePC initial.rip 8, 3, none, none⟩
    exact no_data_grant entry 8
  have g2 : Granted g initial (observe b (instructionAt 9)) := by
    change Granted g initial ⟨sitePC initial.rip 9, 3, none, none⟩
    exact no_data_grant entry 9
  have g3 : Granted g initial (observe c (instructionAt 10)) := by
    change Granted g initial ⟨sitePC initial.rip 10, 3, none, none⟩
    exact no_data_grant entry 10
  have g4 : Granted g initial ⟨sitePC initial.rip 11, 4, some (context initial, 8), none⟩ := by
    refine ⟨caller_code_grant entry 11, ?_, ?_⟩
    · intro p width same
      simp only [Option.some.injEq, Prod.mk.injEq] at same
      obtain ⟨rfl, rfl⟩ := same.symm
      apply read_grant entry
      left
      intro j fit
      exact offset_in (context_valid entry) fit
    · simp
  have g5 : Granted g initial ⟨sitePC initial.rip 12, 5, none, some (scratchWord initial 24, 8)⟩ := by
    refine ⟨caller_code_grant entry 12, ?_, ?_⟩
    · simp
    · intro p width same
      simp only [Option.some.injEq, Prod.mk.injEq] at same
      obtain ⟨rfl, rfl⟩ := same.symm
      apply write_grant entry
      intro j fit
      exact workInside (workWord (off := 24) entry (by decide) j fit)
  refine ⟨f, _, (allocate entry).append (arg0.append (arg1.append (arg2.append (arg3.append (read.append store))))), c13, ⟨rfl, rfl, rfl, stored⟩, actual, rfl, rfl, ?_⟩
  intro event member
  simp only [List.mem_append, List.mem_singleton, or_assoc] at member
  rcases member with h | h | h | h | h | h | h | h
  · exact allocate_trace_granted entry event (List.mem_append_left _ h)
  · exact allocate_trace_granted entry event (List.mem_append_right _ (by simpa using h))
  · exact h ▸ g0
  · exact h ▸ g1
  · exact h ▸ g2
  · exact h ▸ g3
  · exact h ▸ g4
  · exact h ▸ g5
end Discv5.IPFits.X86_64
