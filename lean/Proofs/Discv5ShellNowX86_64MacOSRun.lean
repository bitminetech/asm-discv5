import Proofs.Discv5ShellNowX86_64MacOSReturn

namespace Discv5.ShellNow.X86_64.MacOS
open X86 Discv5.Baseline
set_option maxRecDepth 4000
set_option maxHeartbeats 3000000

def runTrace (api : Val) (c : Completion) (s : Cpu) : List Observation :=
  [observe s ⟨.bin .sub .q (.reg .rsp) (.imm 8),4⟩,
   observe (reserved s) ⟨.mov .d (.reg .rdi) (.imm 4),5⟩,
   observe (arguments s) callInstruction,
   ⟨api,0,none,none,true⟩,
   observe (returned api c s) ⟨.bin .xor .d (.reg .rdx) (.reg .rdx),2⟩,
   observe (cleared api c s) ⟨.mov .d (.reg .rcx) (.imm 1000000),5⟩,
   observe (divisor api c s) ⟨.muldiv .div .q (.reg .rcx),3⟩,
   observe (divided api c s) ⟨.bin .add .q (.reg .rsp) (.imm 8),4⟩,
   observe (released api c s) ⟨.ret,1⟩]

theorem main_member {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s)
    (off : Nat) (fits : off < image.length) :
    (text s.rip).Contains (s.rip + BitVec.ofNat 64 off) :=
  Discv5.ENREndpoint.X86_64.region_offset _ e.codeValid off fits

theorem main_running {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s)
    (off : Nat) (fits : off < image.length) : s.rip + BitVec.ofNat 64 off ≠ continuation s := by
  intro equal
  exact e.returnOutside (equal ▸ main_member e off fits)

theorem main_outside {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s)
    (off : Nat) (fits : off < image.length) : s.rip + BitVec.ofNat 64 off ≠ api := by
  intro equal
  exact e.apiOutside.1 (equal ▸ main_member e off fits)

theorem called_stable {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) : CodeStable s (called api s) := by
  intro a inside
  apply call_frame e a
  intro frame
  exact (e.frameSeparate a frame).1 inside

theorem replay {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) (c : Completion) :
    Replay api (continuation s) c s (runTrace api c s) (finished api c s) := by
  have bd := before_divide e c
  have di := divided_info e c
  have stable0 : CodeStable s s := by intro a ha; rfl
  have stable1 : CodeStable s (reserved s) := by intro a _; rw [reserved_mem]
  have stable2 : CodeStable s (arguments s) := by intro a _; rw [arguments_mem]
  have stable3 : CodeStable s (returned api c s) := by intro a inside; rw [returned_mem]; exact called_stable e a inside
  have stable4 : CodeStable s (cleared api c s) := by intro a inside; rw [bd.2.2.1]; exact called_stable e a inside
  have stable5 : CodeStable s (divisor api c s) := by intro a inside; rw [bd.2.2.2.2.2.2.1]; exact called_stable e a inside
  have stable6 : CodeStable s (divided api c s) := by intro a inside; rw [di.2.1]; exact called_stable e a inside
  have stable7 : CodeStable s (released api c s) := by intro a inside; rw [released_mem e c]; exact called_stable e a inside
  have f0 := fetch_main e stable0 0 4 (by decide) (by simp)
  have f1 := fetch_main e stable1 4 5 (by decide) (reserved_pc s)
  have f2 := fetch_main e stable2 9 6 (by decide) (arguments_pc s)
  have f3 := fetch_main e stable3 15 2 (by decide) (returned_pc api c s)
  have f4 := fetch_main e stable4 17 5 (by decide) bd.2.1
  have f5 := fetch_main e stable5 22 3 (by decide) bd.2.2.2.2.2.1
  have f6 := fetch_main e stable6 25 4 (by decide) di.1
  have f7 := fetch_main e stable7 29 1 (by decide) (released_pc api c s)
  have r0 : s.rip ≠ continuation s := by simpa using main_running e 0 (by decide)
  have a0 : s.rip ≠ api := by simpa using main_outside e 0 (by decide)
  have r1 : (reserved s).rip ≠ continuation s := by simpa [reserved_pc] using main_running e 4 (by decide)
  have a1 : (reserved s).rip ≠ api := by simpa [reserved_pc] using main_outside e 4 (by decide)
  have r2 : (arguments s).rip ≠ continuation s := by simpa [arguments_pc] using main_running e 9 (by decide)
  have a2 : (arguments s).rip ≠ api := by simpa [arguments_pc] using main_outside e 9 (by decide)
  have r3 : (returned api c s).rip ≠ continuation s := by simpa [returned_pc] using main_running e 15 (by decide)
  have a3 : (returned api c s).rip ≠ api := by simpa [returned_pc] using main_outside e 15 (by decide)
  have r4 : (cleared api c s).rip ≠ continuation s := by simpa [bd.2.1] using main_running e 17 (by decide)
  have a4 : (cleared api c s).rip ≠ api := by simpa [bd.2.1] using main_outside e 17 (by decide)
  have r5 : (divisor api c s).rip ≠ continuation s := by simpa [bd.2.2.2.2.2.1] using main_running e 22 (by decide)
  have a5 : (divisor api c s).rip ≠ api := by simpa [bd.2.2.2.2.2.1] using main_outside e 22 (by decide)
  have r6 : (divided api c s).rip ≠ continuation s := by simpa [di.1] using main_running e 25 (by decide)
  have a6 : (divided api c s).rip ≠ api := by simpa [di.1] using main_outside e 25 (by decide)
  have r7 : (released api c s).rip ≠ continuation s := by simpa [released_pc] using main_running e 29 (by decide)
  have a7 : (released api c s).rip ≠ api := by simpa [released_pc] using main_outside e 29 (by decide)
  unfold runTrace
  apply Replay.instruction ⟨.bin .sub .q (.reg .rsp) (.imm 8),4⟩ e.live r0 a0
  · rw [f0]; rfl
  · exact reserve_effect s e.live
  apply Replay.instruction ⟨.mov .d (.reg .rdi) (.imm 4),5⟩ (by simpa [reserved_live] using e.live) r1 a1
  · rw [f1]; rfl
  · exact arguments_effect s e.live
  apply Replay.instruction callInstruction (by simpa [arguments_live] using e.live) r2 a2
  · change decode (fetch (arguments s) 6) = some callInstruction
    rw [f2]; rfl
  · exact call_effect e
  refine @Replay.clock api (continuation s) c (called api s) _ _ ?_ (called_pc api s) e.apiOutside.2 (called_clock api s) ?_
  · simpa [called_live] using e.live
  apply Replay.instruction ⟨.bin .xor .d (.reg .rdx) (.reg .rdx),2⟩ (by simpa [returned_live] using e.live) r3 a3
  · rw [f3]; rfl
  · rfl
  apply Replay.instruction ⟨.mov .d (.reg .rcx) (.imm 1000000),5⟩ bd.1 r4 a4
  · rw [f4]; rfl
  · rfl
  apply Replay.instruction ⟨.muldiv .div .q (.reg .rcx),3⟩ bd.2.2.2.2.1 r5 a5
  · rw [f5]; rfl
  · rfl
  apply Replay.instruction ⟨.bin .add .q (.reg .rsp) (.imm 8),4⟩ (divided_values e c).2 r6 a6
  · rw [f6]; rfl
  · exact release_effect e c
  apply Replay.instruction ⟨.ret,1⟩ (released_live e c) r7 a7
  · rw [f7]; rfl
  · exact ret_effect e c
  exact .done _

theorem run_finished {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) (c : Completion) :
    Finished api c s (finished api c s) (runTrace api c s) ∧ (runTrace api c s).length = 9 := by
  refine ⟨⟨replay e c, ?_⟩, rfl⟩
  rfl

end Discv5.ShellNow.X86_64.MacOS
