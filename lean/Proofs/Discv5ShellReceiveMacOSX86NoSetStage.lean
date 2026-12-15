import Proofs.Discv5ShellReceiveMacOSX86DropStage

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

open Discv5.ShellReceive.MacOSQueue (Queue CancelState)


open Discv5.ShellReceive.X86_64.Linux (EventImage)
open Discv5.ShellReceive (ReceiveRequest)
variable {old : CancelState} {q : Queue} {process : ProcessView} {rights : Clock.Rights}
    {req : ReceiveRequest} {x : Val} {size : Nat}

def Loader.noSet (l : Loader) (s : Cpu) (exports : String → Val) :=
  ((l.allocating s exports).advance s exports Site.allocationErrno.image).unmasked s exports

def noSetChecks (s : Cpu) (p : ProcessView) (old : CancelState) (q : Queue) (choice : SetABI)
    (x : Val) (err : UInt32) (get : NativeVolatile) (abi : ReleaseABI) :=
  allocationChecks s p old choice x q.fd.toBitVec
    (fun dest reply => Binding.SameReply reply
      (allocateSetReturn p dest.mem none (bitmapBytes x q.fd.toBitVec) err)) ++
    ([lookupCheck s p 580 get] ++ unmaskedChecks s p old q abi)

theorem no_set_stage (e : Entry s exports process api rights req) (t : SetTargets s)
    (h : At s exports u 429) (held : Held s process old q 0 u.mem)
    (fd : u.mem.readSize .d (sp s+152) = x) (b : PairBounds x q.fd.toBitVec size)
    (clear : u.regs.r14 = 0) (err : UInt32) (choice : SetABI) (get : NativeVolatile) (abi : ReleaseABI)
    (current : LoadedAt s u exports l) (area : LoadArea watch s process)
    (handler : HandlerArea watch s process) (output : IdleArea watch s) :
    ∃ tr v, NoSet s u exports process old q x err choice get abi tr v ∧ tr.length = 49 ∧
      Restored s v ∧ EventImage s v (nativeIdle err) ∧
      Stage watch s exports u v l (l.noSet s exports) 74 (noSetChecks s process old q choice x err get abi) := by
  let reply := setReply s process x q.fd.toBitVec u.mem none err
  have frame : Protect s exports (allocMem s u.mem) reply.memory :=
    Protect.frame e.layout ((Preserves.refl s process _).errno err)
  obtain ⟨front,w,run,k,point,mem,_,_,ready,_,lead⟩ :=
    allocate_stage e.layout h held fd b t.failure choice reply frame current area area.keep
      ((pushed_frame s 476 (pushed s 433 u.mem) process).errno err)
      (fun dest reply => Binding.SameReply reply
        (allocateSetReturn process dest.mem none (bitmapBytes x q.fd.toBitVec) err))
      (fun writes support dest mem =>
        errno_overlay (p := process) mem (fun w m => (area.data _ (.inl (support w m))).2.2) 0 (some err))
  have keep : Held s process old q 0 w.mem := by
    rw [mem]; exact held.keep ((alloc_kept e.layout _).errno e.layout err)
  have read : w.mem.readSize .d process.errnoAddress = err.toBitVec.zeroExtend 64 := by
    rw [mem];exact read_errno _ _ err
  obtain ⟨tail,v,last,n,back,image,lastStage⟩ :=
    drop_disabled_stage e t point keep (ready.trans clear) err read get abi lead.loaded area handler output
  exact ⟨_,v,⟨front,tail,w,rfl,run,last⟩,by simp [k,n],back,image,lead.append lastStage⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
