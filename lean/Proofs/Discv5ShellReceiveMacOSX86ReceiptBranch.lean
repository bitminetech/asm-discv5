import Proofs.Discv5ShellReceiveMacOSX86RegisterRun

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress continuation read_word_unchanged writeN_outside)
open Discv5.Action.X86_64 (Access)
open Discv5.ShellReceive.MacOS.Imports (Image intelImages)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)
open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns validError)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

namespace Timer

variable {s u v w : Cpu} {exports : String → Val} {process : ProcessView}
    {m n o : Mem} {pc : Nat} {op : Service}


open Discv5.ShellReceive.X86_64.Linux (EventImage)
open Discv5.ShellReceive.MacOSQueue (Ownership Fresh reserve)
variable {api : Val} {rights : Clock.Rights} {req : ReceiveRequest} {c : ClockReply}
  {due : Nat} {old : CancelState} {r : QueueOutput} {q : Queue}

variable {origin : Nat} {reg : Registration origin due}


theorem sign_branch (h : At s exports u 309) (a : Layout s process)
    (bad : canonical (s.rip+590) = true) :
    ∃ tr v, tr.length = 3 ∧ Segment s.rip (continuation s) u tr v ∧
      At s exports v (if errorBit u then 590 else 320) ∧ v.mem = u.mem ∧ v.regs.r14 = 0 := by
  have clear := h.retire a.outside 55 (by decide +kernel)
    ⟨.bin .xor .d (.reg .r14) (.reg .r14),3⟩ (by decide +kernel)
  have f := clear_reg h.live .r14 3
  have point : At s exports (clearReg u .r14 3) 312 := f.advance h rfl rfl rfl
  obtain ⟨tr,v,n,body,post,mem,regs⟩ := point.sign a.outside 56 57 (by decide +kernel)
    (by decide +kernel) 270 6 590 320 (by decide +kernel) (by decide +kernel) (by decide) rfl bad
  have sign : errorBit (clearReg u .r14 3) = errorBit u := by rw [errorBit,f.result];rfl
  rw [sign] at post
  exact ⟨_,v,by simp [n],clear.append body,post,mem.trans f.mem,by rw [regs,f.result];rfl⟩

theorem receipt_condition (u : Cpu) :
    Cc.ne.eval (testRet u .q .r13 3).flags = decide (u.regs.r13 ≠ 0) := by
  have full (x : Val) : Value.trunc .q x = x := BitVec.and_allOnes
  simp [testRet,Regs.get,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,full]
  by_cases zero : u.regs.r13 = 0#64 <;> simp [zero]

theorem receipt_branch (h : At s exports u 320) (a : Layout s process)
    (bad : canonical (s.rip+598) = true) :
    let value := u.mem.readSize .q (sp s+80)
    ∃ tr v, tr.length = 3 ∧ Segment s.rip (continuation s) u tr v ∧
      At s exports v (if value = 0 then 334 else 598) ∧ v.mem = u.mem ∧
      v.regs.r14 = u.regs.r14 ∧ v.regs.r13 = value := by
  have load := h.retire a.outside 58 (by decide +kernel)
    ⟨.mov .q (.reg .r13) (.mem (atStack 80)),5⟩ (by decide +kernel)
  rw [stack_load64 _ _ _ _ h.live,show u.regs.rsp = sp s from h.stack] at load
  let value := u.mem.readSize .q (sp s+80)
  let x := {u with rip := u.rip+5,regs := u.regs.set .r13 value}
  have f : Pure u x 5 (u.regs.set .r13 value) := ⟨h.live,rfl,rfl,rfl,rfl⟩
  have point : At s exports x 325 := f.advance h rfl rfl rfl
  have test := point.retire a.outside 59 (by decide +kernel)
    ⟨.bin .test .q (.reg .r13) (.reg .r13),3⟩ (by decide +kernel)
  rw [test_retired _ _ _ _ point.live] at test
  have g : Pure x (testRet x .q .r13 3) 3 x.regs := ⟨point.live,rfl,rfl,rfl,rfl⟩
  obtain ⟨tail,k,run,post⟩ := (g.advance point rfl rfl rfl).jump a.outside 60 (by decide +kernel)
    .ne 264 6 598 334 (by decide +kernel) (by decide) rfl bad _ (receipt_condition x)
  have dest : (if decide (x.regs.r13 ≠ 0) then 598 else (334 : Nat)) =
      (if value = 0 then 334 else 598) := by
    rw [show x.regs.r13 = value by rfl];by_cases nz : value = 0 <;> simp [nz]
  refine ⟨_,_,by simp [k],(load.append test).append run,?_,rfl,rfl,rfl⟩
  exact (show At s exports _ (if value = 0 then 334 else 598) from by rw [← dest]; exact post)

end Timer

end Discv5.ShellReceive.MacOS.X86_64
