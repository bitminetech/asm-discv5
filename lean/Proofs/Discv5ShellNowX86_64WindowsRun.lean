import Proofs.Discv5ShellNowX86_64WindowsExecute

namespace Discv5.ShellNow.X86_64.Windows
open X86 Discv5.Baseline
set_option maxRecDepth 4000
set_option maxHeartbeats 3000000

def runTrace (api : Val) (c : Completion) (s : Cpu) : List Observation :=
  [observe s ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩,
   observe (reserved s) ⟨.lea .q .rcx outputOperand, 5⟩,
   observe (arguments s) ⟨.call (.rel 3890), 5⟩,
   observe (called s) importInstruction,
   observeAPI c ((called s).setRip api),
   observe (returned api c s) loadInstruction,
   observe (loaded api c s) ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩,
   observe (cleared api c s) ⟨.mov .d (.reg .rcx) (.imm 10000), 5⟩,
   observe (divisor api c s) ⟨.muldiv .div .q (.reg .rcx), 3⟩,
   observe (divided api c s) ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩,
   observe (released api c s) ⟨.ret, 1⟩]

private theorem mainStep {g : Grants} {api : Val} {s u v w : Cpu} {trace : List Observation}
    (entry : Entry g api s) (off : Nat) (i : Instr)
    (fit : off + i.len ≤ image.length) (atPC : u.rip = s.rip + BitVec.ofNat 64 off)
    (live : u.ms = none) (stable : CodeStable s u)
    (decoded : decode ((image.drop off).take i.len) = some i)
    (retired : step i u = v) (tail : Replay api (continuation s) c v trace w) :
    Replay api (continuation s) c u (observe u i :: trace) w := by
  apply Replay.instruction i live (atPC ▸ main_running entry off (by
    have : 0 < i.len := by
      cases h : i.len with
      | zero => simp [h, decode] at decoded
      | succ n => omega
    omega)) (atPC ▸ main_outside entry off (by
    have : i.len ≠ 0 := by
      intro h
      simp [h, decode] at decoded
    omega)) _ retired tail
  rw [fetch_main entry stable off i.len fit atPC]
  exact decoded

theorem replay {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) (c : Completion) :
    Replay api (continuation s) c s (runTrace api c s) (finished api c s) := by
  have stableReturned := returned_main_stable e c
  have stable (u : Cpu) (mem : u.mem = (returned api c s).mem) : CodeStable s u := by
    intro a ha
    rw [mem]
    exact stableReturned a ha
  have values := before_divide e c
  have finish := divided_info e c
  have rImport : (called s).rip ≠ continuation s := by
    rw [called_pc]; intro equal; exact e.returnOutside.2 (equal ▸ import_member e)
  have aImport : (called s).rip ≠ api := by
    rw [called_pc]; intro equal; exact e.apiOutside.2.1 (equal ▸ import_member e)
  unfold runTrace
  apply mainStep e 0 _ (by decide) (by simp) e.live (by intro a ha; rfl) (by decide +kernel)
    (reserve_effect s e.live)
  apply mainStep e 4 _ (by decide) (reserved_pc s) (by simpa [reserved_live] using e.live)
    (by intro a ha; rw [reserved_mem]) (by decide +kernel) (arguments_effect s e.live)
  apply mainStep e 9 _ (by decide) (arguments_pc s) (by simpa [arguments_live] using e.live)
    (by intro a ha; rw [arguments_mem]) (by decide +kernel) (call_effect s e.live e.importCanonical)
  apply Replay.instruction importInstruction (by simpa [called_live] using e.live) rImport aImport
  · change decode (fetch (called s) importImage.length) = some importInstruction
    rw [fetch_import e (called_import_stable e) (called_pc s)]
    exact decode_import
  · exact jump_import e
  refine @Replay.clock api (continuation s) c ((called s).setRip api) _ _ ?_ rfl ?_ (called_output s) ?_
  · simpa [called_live] using e.live
  · exact e.apiOutside.2.2
  apply mainStep e 14 _ (by decide) (returned_pc api c s) (by simpa [returned_live] using e.live)
    stableReturned (by decide +kernel) (load_effect e c)
  apply mainStep e 19 _ (by decide) (loaded_pc api c s) (by simpa [loaded_live] using e.live)
    (stable _ (loaded_mem api c s)) (by decide +kernel) rfl
  apply mainStep e 21 _ (by decide) values.2.1 values.1 (stable _ values.2.2.1) (by decide +kernel) rfl
  apply mainStep e 26 _ (by decide) values.2.2.2.2.2.1 values.2.2.2.2.1
    (stable _ values.2.2.2.2.2.2.1) (by decide +kernel) rfl
  apply mainStep e 29 _ (by decide) finish.1 (divided_values e c).2 (stable _ finish.2.1)
    (by decide +kernel) (release_effect e c)
  apply mainStep e 33 _ (by decide) (released_pc api c s) (released_live e c)
    (released_main_stable e c) (by decide +kernel) (ret_effect e c)
  exact .done _

theorem run_finished {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) (c : Completion) :
    Finished api c s (finished api c s) (runTrace api c s) ∧
    (runTrace api c s).length = 11 := by
  refine ⟨⟨replay e c, ?_⟩, rfl⟩
  rfl

theorem finished_value {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) (c : Completion) :
    (finished api c s).regs.rax = c.value / 10000 := by
  change (released api c s).regs.rax = c.value / 10000
  exact released_rax e c

theorem finished_stack (api : Val) (c : Completion) (s : Cpu) :
    (finished api c s).regs.rsp = s.regs.rsp + 8 := by
  simp [finished, Cpu.setRip, Cpu.setReg, Regs.set, Value.writeView]

end Discv5.ShellNow.X86_64.Windows
