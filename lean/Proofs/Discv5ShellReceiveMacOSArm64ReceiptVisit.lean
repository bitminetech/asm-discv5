import Proofs.Discv5ShellReceiveMacOSArm64CopyMap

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

variable {origin due : Nat} {poll : PairPollResult due origin} {reg : Registration origin due}

namespace CopyMap

theorem receipt (c : Context) (e : Kevent64Receipt) :
    CopyMap watch c (fun m => registrationBytes e m (c.sp+112)) := by
  have first := (identity (watch := watch) c).quad 112 e.ident (by decide)
  have filter := first.half 120 e.filter (by decide)
  have flags := filter.half 122 e.flags (by decide)
  have ff := flags.word 124 e.fflags (by decide)
  have data := ff.quad 128 e.data (by decide)
  have user := data.quad 136 e.userData (by decide)
  have ext := user.quad 144 e.ext0 (by decide)
  simp only [registrationBytes,BitVec.add_assoc,BitVec.reduceAdd]
  exact ext.quad 152 e.ext1 (by decide)

theorem registration (c : Context) (reg : Registration origin due) :
    CopyMap watch c (fun m => registerMemory c m reg) := by
  cases reg with
  | systemError e _ => exact errno c e
  | receiptError e _ => exact receipt c (registrationReceipt (e.toBitVec.zeroExtend 64))
  | queued | active => exact receipt c (registrationReceipt 0)

theorem pair (c : Context) (poll : PairPollResult due origin) :
    CopyMap watch c (fun m => pairMemory c m poll) := by
  have report (x y : BitVec 16) : CopyMap watch c (fun m => reported c m x y) :=
    ((identity c).half 206 x (by decide)).half 214 y (by decide)
  cases poll with
  | error e _ => exact errno c e
  | socket x y _ => exact report x y
  | elapsed => exact report 0 1
  | unreliableQueue flags _ => exact report 0 flags
  | pending | canceled => exact identity c

end CopyMap

theorem Invocation.registration_visit {out : RegisterOutput reg}
    (h : Invocation c Service.installTimer s arg abi (registerReply c s reg out) tr t)
    (active : Active c s) (current : LoadedAt c s l) (area : LoadArea watch c) :
    Visit watch c Service.installTimer s arg abi (registerReply c s reg out) t l
      (fun dest reply => reply = registerReply c dest reg out) :=
  Invocation.copy_visit (value := out.value) h active current area (CopyMap.registration c reg)

theorem Invocation.pair_visit {out : PairOutput poll}
    (h : Invocation c Service.pairPoll s arg abi (pairReply c s poll out) tr t)
    (active : Active c s) (current : LoadedAt c s l) (area : LoadArea watch c) :
    Visit watch c Service.pairPoll s arg abi (pairReply c s poll out) t l
      (fun dest reply => reply = pairReply c dest poll out) :=
  Invocation.copy_visit (value := out.value) h active current area (CopyMap.pair c poll)

end Timer

end Discv5.ShellReceive.MacOS.ARM64
