import Proofs.Discv5ShellReceiveMacOSX86JourneyExit

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns validError Event received)
open Discv5.ShellReceive.X86_64.Linux (EventImage)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState Ownership Fresh reserve)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

namespace Timer.Exchange

variable {i : Input} {c : ClockReply} {due : Nat}

open Discv5.ShellNow.X86_64.MacOS (Untouched)
open Discv5.Bucket.X86_64 (continuation)

structure ReturnABI (s v : Cpu) : Prop where
  pc : v.rip = continuation s
  sp : v.regs.rsp = s.regs.rsp + 8
  returned : v.ms = none
  success : v.regs.rax = 0
  direction : v.flags.df = false
  nonvolatile : Untouched s v

theorem return_abi {s v : Cpu} (frame : Restored s v) (forward : s.flags.df = false)
    (ambient : Ambient s v) : ReturnABI s v := by
  refine ⟨frame.pc,frame.sp,frame.active,frame.status,ambient.1.trans forward,?_,ambient⟩
  intro reg preserved
  cases reg <;> simp at preserved
  all_goals
    first
    | exact frame.saved 0 (by decide)
    | exact frame.saved 1 (by decide)
    | exact frame.saved 2 (by decide)
    | exact frame.saved 3 (by decide)
    | exact frame.saved 4 (by decide)
    | exact frame.saved 5 (by decide)

theorem completed_abi (g : Loans i) (r : Response i c) :
    ∃ tr v event, r.run tr v ∧ r.finish = .returned event ∧ Final i c tr v event ∧
      r.resources ∧ ReturnABI i.s v := by
  obtain ⟨tr,v,event,run,finish,final,resources⟩ := completed g r
  exact ⟨tr,v,event,run,finish,final,resources,
    return_abi final.frame g.entry.start.entry.forward (response_journey r run).ambient⟩

theorem paused_abi (g : Loans i) (pause : Pause i c) :
    ∃ tr v, pause.path tr v ∧ tr.length ≤ 164 ∧ ClockGranted i.s i.api i.rights tr.clock ∧
      v.ms = none ∧ pause.ownership v ∧ pause.cleanup v ∧ Ambient i.s v ∧ v.flags.df = false := by
  obtain ⟨tr,v,run,n,granted,live,ownership,cleanup⟩ := suspended_cleanup g pause
  have ambient := (pause_journey pause run).ambient
  exact ⟨tr,v,run,n,granted,live,ownership,cleanup,ambient,
    ambient.1.trans g.entry.start.entry.forward⟩

end Timer.Exchange

end Discv5.ShellReceive.MacOS.X86_64
