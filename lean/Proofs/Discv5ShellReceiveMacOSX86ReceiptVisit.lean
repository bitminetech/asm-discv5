import Proofs.Discv5ShellReceiveMacOSX86CopyMap

namespace Discv5.ShellReceive.MacOS.X86_64

variable {watch : BitVec 64 → Prop}

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

open Discv5.ShellReceive.MacOS.Imports

namespace Timer

variable {pc : Nat} {op : Service} {site : Site pc op} {arg : NativeRequest}
    {abi : NativeVolatile} {r : Return} {l : Loader} {p : ProcessView}

variable {origin due : Nat} {poll : PairPollResult due origin} {reg : Registration origin due}

namespace CopyMap

theorem receipt (s : Cpu) (p : ProcessView) (e : Kevent64Receipt) :
    CopyMap watch s p (fun m => Kevent64Receipt.store e m (sp s+64)) := by
  have first := (identity (watch := watch) s p).store 64 .q e.ident (by decide)
  have filter := first.store 72 .w (e.filter.zeroExtend 64) (by decide)
  have flags := filter.store 74 .w (e.flags.zeroExtend 64) (by decide)
  have ff := flags.store 76 .d (e.fflags.zeroExtend 64) (by decide)
  have data := ff.store 80 .q e.data (by decide)
  have user := data.store 88 .q e.userData (by decide)
  have ext := user.store 96 .q e.ext0 (by decide)
  simp only [Kevent64Receipt.store,BitVec.add_assoc,BitVec.reduceAdd]
  exact ext.store 104 .q e.ext1 (by decide)

theorem registration (s : Cpu) (p : ProcessView) (reg : Registration origin due) :
    CopyMap watch s p (fun m => registerMemory s p m reg) := by
  cases reg with
  | systemError e _ => exact errno s p e
  | receiptError e _ => exact receipt s p (registrationReceipt (e.toBitVec.zeroExtend 64))
  | queued | active => exact receipt s p (registrationReceipt 0)

theorem pair (s : Cpu) (p : ProcessView) (poll : PairPollResult due origin) :
    CopyMap watch s p (fun m => pairMemory s p m poll) := by
  have report (x y : BitVec 16) : CopyMap watch s p (fun m => reported s m x y) := by
    simp only [reported,writePairPoll,BitVec.add_assoc,BitVec.reduceAdd]
    exact ((identity s p).store 158 .w (x.zeroExtend 64) (by decide)).store 166 .w
      (y.zeroExtend 64) (by decide)
  cases poll with
  | error e _ => exact errno s p e
  | socket x y _ => exact report x y
  | elapsed => exact report 0 1
  | unreliableQueue flags _ => exact report 0 flags
  | pending | canceled => exact identity s p

end CopyMap

theorem Invocation.registration_visit {out : RegisterOutput reg}
    (h : Invocation s exports Site.arm u arg abi (registerReply s p u.mem out) xs v)
    (atSite : At s exports u 304) (layout : Layout s p)
    (current : LoadedAt s u exports l) (area : LoadArea watch s p) :
    Visit watch s u exports Site.arm arg abi (registerReply s p u.mem out) v l
      (fun dest reply => Binding.SameReply reply ⟨out.value,registerMemory s p dest.mem reg⟩) :=
  Invocation.copy_visit (value := out.value) h atSite layout current area (CopyMap.registration s p reg)

theorem Invocation.pair_visit {out : PairOutput poll}
    (h : Invocation s exports Site.pair u arg abi (pairReply s p u.mem out) xs v)
    (atSite : At s exports u 383) (layout : Layout s p)
    (current : LoadedAt s u exports l) (area : LoadArea watch s p) :
    Visit watch s u exports Site.pair arg abi (pairReply s p u.mem out) v l
      (fun dest reply => Binding.SameReply reply ⟨out.value,pairMemory s p dest.mem poll⟩) :=
  Invocation.copy_visit (value := out.value) h atSite layout current area (CopyMap.pair s p poll)

end Timer

end Discv5.ShellReceive.MacOS.X86_64
