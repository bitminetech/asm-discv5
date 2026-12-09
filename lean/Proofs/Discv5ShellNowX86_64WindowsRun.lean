import Proofs.Discv5ShellNowX86_64WindowsExecute

namespace Discv5.ShellNow.X86_64.Windows
open X86 Discv5.Baseline
set_option maxRecDepth 4000
set_option maxHeartbeats 3000000

def runTrace (api : Val) (c : Completion) (s : Cpu) : List Observation :=
  [observe s ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩,
   observe (reserved s) ⟨.call (.rel 3831), 5⟩,
   observe (called s) importInstruction,
   ⟨api, 0, none, none, true, c.homeWrites.map (fun (i, _) => (called s).regs.rsp + 8 + BitVec.ofNat 64 i.val)⟩,
   observe (returned api c s) ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩,
   observe (released api c s) ⟨.ret, 1⟩]

theorem replay {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) (c : Completion) :
    Replay api (continuation s) c s (runTrace api c s) (finished api c s) := by
  have stable0 : CodeStable s s := by intro a ha; rfl
  have stable1 : CodeStable s (reserved s) := by intro a _; rw [reserved_mem]
  have f0 := fetch_main e stable0 0 4 (by decide) (by simp)
  have f1 := fetch_main e stable1 4 5 (by decide) (by exact reserved_pc s)
  have f2 := fetch_import e (called_import_stable e) (called_pc s)
  have f3 := fetch_main e (returned_main_stable e c) 9 4 (by decide) (returned_pc api c s)
  have f4 := fetch_main e (released_main_stable e c) 13 1 (by decide) (released_pc api c s)
  have r0 : s.rip ≠ continuation s := by simpa using main_running e 0 (by decide)
  have a0 : s.rip ≠ api := by simpa using main_outside e 0 (by decide)
  have r1 : (reserved s).rip ≠ continuation s := by simpa [reserved_pc] using main_running e 4 (by decide)
  have a1 : (reserved s).rip ≠ api := by simpa [reserved_pc] using main_outside e 4 (by decide)
  have r2 : (called s).rip ≠ continuation s := by
    rw [called_pc]; intro equal; exact e.returnOutside.2 (equal ▸ import_member e)
  have a2 : (called s).rip ≠ api := by
    rw [called_pc]; intro equal; exact e.apiOutside.2.1 (equal ▸ import_member e)
  have r3 : (returned api c s).rip ≠ continuation s := by simpa [returned_pc] using main_running e 9 (by decide)
  have a3 : (returned api c s).rip ≠ api := by simpa [returned_pc] using main_outside e 9 (by decide)
  have r4 : (released api c s).rip ≠ continuation s := by simpa [released_pc] using main_running e 13 (by decide)
  have a4 : (released api c s).rip ≠ api := by simpa [released_pc] using main_outside e 13 (by decide)
  unfold runTrace
  apply Replay.instruction ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩ e.live r0 a0
  · rw [f0]; rfl
  · exact reserve_effect s e.live
  apply Replay.instruction ⟨.call (.rel 3831), 5⟩ (by simpa [reserved_live] using e.live) r1 a1
  · rw [f1]; rfl
  · exact call_effect s e.live e.importCanonical
  apply Replay.instruction importInstruction (by simpa [called_live] using e.live) r2 a2
  · change decode (fetch (called s) importImage.length) = some importInstruction
    rw [f2]; exact decode_import
  · exact jump_import e
  refine @Replay.clock api (continuation s) c ((called s).setRip api) _ _ ?_ rfl ?_ ?_
  · simpa [called_live] using e.live
  · exact e.apiOutside.2.2
  apply Replay.instruction ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩ (by simpa [returned_live] using e.live) r3 a3
  · rw [f3]; rfl
  · exact release_effect api c s e.live
  apply Replay.instruction ⟨.ret, 1⟩ (by simpa [released_live] using e.live) r4 a4
  · rw [f4]; rfl
  · exact ret_effect e c
  exact .done _


theorem run_finished {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) (c : Completion) :
    Finished api c s (finished api c s) (runTrace api c s) ∧
    (runTrace api c s).length = 6 := by
  refine ⟨⟨replay e c, ?_⟩, rfl⟩
  rfl

theorem finished_value (api : Val) (c : Completion) (s : Cpu) :
    (finished api c s).regs.rax = c.value := by
  change (released api c s).regs.rax = c.value
  exact released_rax api c s

theorem finished_stack (api : Val) (c : Completion) (s : Cpu) :
    (finished api c s).regs.rsp = s.regs.rsp + 8 := by
  simp [finished, Cpu.setRip, Cpu.setReg, Regs.set, Value.writeView]

end Discv5.ShellNow.X86_64.Windows
