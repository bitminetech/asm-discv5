import Proofs.Discv5IPFitsX86_64SlotGrants
import Proofs.Discv5IPFitsX86_64Advance

namespace Discv5.IPFits.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 6500
set_option maxHeartbeats 1800000

theorem advance_slot_granted {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 57 s) {i : Nat} {counts : Counts} (listed : i < slots)
    (args : LoopArgs initial s i counts) :
    ∃ t trace, Replay initial.rip (returnPC initial) s trace t ∧
      Cursor initial (if i + 1 < slots then 32 else 60) t ∧
      LoopArgs initial t (i + 1) counts ∧ t.flags.df = s.flags.df ∧ trace.length = 3 ∧ ∀ event ∈ trace, Granted g initial event := by
  obtain ⟨t, trace, run, next, argsT, df, length⟩ := advance_slot entry cursor listed args
  let a := (((s.setFlags (Flags.add .q s.regs.r13 448 s.flags)).setReg .q .r13
    (s.regs.r13 + 448)).setRip (sitePC initial.rip 58))
  have effect : step (instructionAt 57) s = a := by
    rw [show instructionAt 57 = ⟨.bin .add .q (.reg .r13) (.imm 448), 7⟩ from rfl,
      Discv5.Bucket.X86_64.immediate_add s .r13 448 7 cursor.live,
      cursor.here, next_pc _ 57 58 7 (by decide)]
    rfl
  have ran := cursor.retireAt entry effect
  have c58 : Cursor initial 58 a := cursor.keep rfl rfl rfl rfl
  let b : Cpu := {a with
    regs := a.regs.set .r14 (a.regs.r14 - 1)
    flags := Flags.dec .q a.regs.r14 a.flags
    rip := sitePC initial.rip 59}
  have effectDec : step (instructionAt 58) a = b := by
    rw [show instructionAt 58 = ⟨.un .dec .q (.reg .r14), 3⟩ from rfl,
      step_dec_reg .q .r14 c58.live, c58.here, next_pc _ 58 59 3 (by decide)]
    simp [b, Cpu.getReg, Regs.get, Flags.subResult, Value.writeView_q]
  have ranDec := c58.retireAt entry effectDec
  have c59 : Cursor initial 59 b := c58.keep rfl rfl rfl rfl
  obtain ⟨jump, _⟩ := c59.branchAt (yes := 32) (no := 60) entry .ne 2 (-105)
    (Cc.ne.eval b.flags) rfl rfl rfl rfl
  have candidate := ran.append (ranDec.append jump)
  have traceEq := (run.same_length candidate (by simpa using length)).2
  refine ⟨t, trace, run, next, argsT, df, length, ?_⟩
  rw [traceEq]
  have firstGrant : Granted g initial (observe s (instructionAt 57)) := by
    change Granted g initial ⟨s.rip, 7, none, none⟩
    rw [cursor.here]
    exact no_data_grant entry 57
  have secondGrant : Granted g initial (observe a (instructionAt 58)) := by
    change Granted g initial ⟨a.rip, 3, none, none⟩
    exact no_data_grant entry 58
  intro event member
  simp only [List.mem_append, List.mem_singleton] at member
  rcases member with h | h | h
  · exact h ▸ firstGrant
  · exact h ▸ secondGrant
  · exact h ▸ no_data_grant entry 59

end Discv5.IPFits.X86_64
