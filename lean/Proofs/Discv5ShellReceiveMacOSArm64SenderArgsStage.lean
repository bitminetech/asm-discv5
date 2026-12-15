import Proofs.Discv5ShellReceiveMacOSArm64EndpointStage
import Proofs.Discv5ShellReceiveMacOSArm64ReceiveSignStage

namespace Discv5.ShellReceive.MacOS.ARM64

variable {watch : BitVec 64 → Prop}

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellSockaddr.ARM64 (observe Observation)

set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)
open Discv5.ShellReceive (ReceiveRequest)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)

open Discv5.ShellReceive.MacOS.X86_64 (PairPollResult)
open Now (savedBase)

open Discv5.ShellNow.ARM64.System (sitePC)

namespace Timer

variable {c : Context} {s t : State} {n : Nat} {op : NativeService} {site : Service.Site n op}
    {arg : Request} {abi : ABICompletion} {r : ServiceReturn} {tr : List Observation} {l : Loader}


theorem sender_args_stage (h : Active c s) (pc : s.pc = sitePC c.base 190)
    (current : LoadedAt c s l) (area : LoadArea watch c) :
    Stage watch c s (senderArguments.foldl (fun t ins => (linkedProgram c.base).evalInst ins t) s) l l 3 [] := by
  obtain ⟨xs,n,run⟩ := sender_argument_segment h.loans.idle.image h.live pc
    (fun i => h.loans.idle.outside (senderArgSlot i))
  have same := (sender_arguments_execution c.base s).2.1
  apply Stage.silent run current area same n
  obtain ⟨_,rfl,len,second⟩ := run.uncons (senderArgSlot 0) pc h.loans.idle.image
    (sender_arg_decode 0) (n := 2) n
  have m : (linkedProgram c.base).evalInst senderArguments[0] s =
      (s.writeReg64 (.gpr 22) (s.readReg64 .x0)).advancePC :=
    Discv5.Action.ARM64.move_gpr c.base s (.gpr 22) .x0
  erw [m] at second
  obtain ⟨_,rfl,k,third⟩ := second.uncons (senderArgSlot 1) (advance pc) h.loans.idle.image
    (sender_arg_decode 1) (n := 1) len
  let v := (s.writeReg64 (.gpr 22) (s.readReg64 .x0)).advancePC
  have a : (linkedProgram c.base).evalInst senderArguments[1] v =
      (v.writeReg64 .x0 (v.sp + 64)).advancePC := addImmediate c.base v .x0 .sp 64
  erw [a] at third
  obtain ⟨_,rfl,zero,_⟩ := third.uncons (senderArgSlot 2)
    (advance (show v.pc = sitePC c.base 191 from advance pc)) h.loans.idle.image
    (sender_arg_decode 2) (n := 0) k
  rw [List.eq_nil_of_length_eq_zero zero]
  intro o mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl <;> exact ⟨rfl,rfl⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
