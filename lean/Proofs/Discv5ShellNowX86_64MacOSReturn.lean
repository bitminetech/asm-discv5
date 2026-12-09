import Proofs.Discv5ShellNowX86_64MacOSDivide

namespace Discv5.ShellNow.X86_64.MacOS
open X86 Discv5.Baseline
set_option maxRecDepth 4000
set_option maxHeartbeats 3000000

def released (api : Val) (c : Completion) (s : Cpu) : Cpu :=
  let t := divided api c s
  (((t.setFlags (Flags.add .q t.regs.rsp 8 t.flags)).setReg .q .rsp
    (t.regs.rsp + 8)).setRip (s.rip + 29))

theorem release_effect {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) (c : Completion) :
    step ⟨.bin .add .q (.reg .rsp) (.imm 8),4⟩ (divided api c s) = released api c s := by
  have active := (divided_values e c).2
  rw [Discv5.Bucket.X86_64.immediate_add _ .rsp 8 4 active]
  simp [released, (divided_info e c).1, BitVec.add_assoc, Regs.get]

theorem released_pc (api : Val) (c : Completion) (s : Cpu) : (released api c s).rip = s.rip + 29 := by rfl

theorem released_sp {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) (c : Completion) :
    (released api c s).regs.rsp = s.regs.rsp := by
  simp only [released, Cpu.setRip, Cpu.setReg, Cpu.setFlags, Regs.set, Value.writeView]
  rw [(divided_info e c).2.2]
  exact BitVec.sub_add_cancel _ _

theorem released_rax {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) (c : Completion) :
    (released api c s).regs.rax = c.value / 1000000 := by exact (divided_values e c).1

theorem released_live {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) (c : Completion) :
    (released api c s).ms = none := by exact (divided_values e c).2

theorem released_mem {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) (c : Completion) :
    (released api c s).mem = (called api s).mem := by exact (divided_info e c).2.1

theorem released_return {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) (c : Completion) :
    continuation (released api c s) = continuation s := by
  unfold continuation
  rw [released_sp e c, released_mem e c]
  apply Mem.readN_congr
  intro j fit
  apply call_frame e
  intro frame
  apply (e.frameSeparate _ frame).2.2
  exact Discv5.ENREndpoint.X86_64.region_offset _ e.returnValid j (by
    change j < 8 at fit
    exact fit)

def finished (api : Val) (c : Completion) (s : Cpu) : Cpu :=
  ((released api c s).setReg .q .rsp (s.regs.rsp + 8)).setRip (continuation s)

theorem ret_effect {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) (c : Completion) :
    step ⟨.ret,1⟩ (released api c s) = finished api c s := by
  have target : canonical (Discv5.Bucket.X86_64.continuation (released api c s)) = true := by
    change canonical (continuation (released api c s)) = true
    rw [released_return e]
    exact e.resume.1
  rw [Discv5.Bucket.X86_64.return_effect _ (released_live e c) target]
  simp [finished, released_sp e c, show Discv5.Bucket.X86_64.continuation (released api c s) = continuation s from released_return e c]

theorem finished_value {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) (c : Completion) :
    (finished api c s).regs.rax = c.value / 1000000 := by exact released_rax e c

theorem finished_stack (api : Val) (c : Completion) (s : Cpu) :
    (finished api c s).regs.rsp = s.regs.rsp + 8 := by
  simp [finished, Cpu.setRip, Cpu.setReg, Regs.set, Value.writeView]

theorem finished_frame {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) (c : Completion) :
    Frame s (finished api c s) := by
  intro a outside
  change (released api c s).mem.read a = _
  rw [released_mem e c]
  exact call_frame e a outside

end Discv5.ShellNow.X86_64.MacOS
