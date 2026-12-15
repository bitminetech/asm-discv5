import Proofs.Discv5ShellReceiveMacOSX86AllocateStage
import Proofs.Discv5ShellReceiveMacOSX86SelectError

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
    {req : ReceiveRequest}

def Loader.unmasked (l : Loader) (s : Cpu) (exports : String → Val) :=
  (l.advance s exports Cleanup.closeImage).advance s exports afterRelease.site.image

def unmaskedChecks (s : Cpu) (p : ProcessView) (old : CancelState) (q : Queue) (abi : ReleaseABI) :=
  [closeCheck s p q.fd.toUInt32 (s.rip+640) abi.close abi.result,restoreCheck s p 640 old abi.restore]

theorem release_disabled_stage (a : Layout s process) (t : CleanupTargets s) (h : At s exports u 607)
    (held : Held s process old q 0 u.mem) (abi : ReleaseABI)
    (current : LoadedAt s u exports l) (area : LoadArea watch s process) (handler : HandlerArea watch s process) :
    ∃ tr v, DisabledRun s u exports process old q abi tr v ∧ tr.length = 15 ∧
      At s exports v 654 ∧ Detached s process old q 0 v.mem ∧
      v.regs.r13 = u.regs.r13 ∧ v.regs.r14 = u.regs.r14 ∧
      Stage watch s exports u v l (l.unmasked s exports) 25 (unmaskedChecks s process old q abi) := by
  obtain ⟨body,x,n,run,site,d,_,arg,e,f⟩ := unlink a h held
  obtain ⟨_,len,path⟩ := (unlink_block a h held).run a.outside
  rw [cleanup_unlink u h.live] at path
  have eq := (Retired.same_length (step := LinkedStep s.rip (continuation s)) linked_unique
    run.block path.block (n.trans len.symm)).2
  have first := unlink_stage a h held current area handler
  rw [← eq] at first
  obtain ⟨call,y,last,j,post,kept,_,e',f',second⟩ :=
    direct_call_stage a t site d arg abi.close abi.result first.loaded area
  obtain ⟨tail,v,path,k,point,mem,err,ready,_,third⟩ :=
    restore_stage post a afterRelease kept.saved abi.restore second.loaded area
  refine ⟨_,v,⟨body,call,tail,x,y,rfl,run,last,path⟩,by simp [n,j,k],point,?_,
    err.trans (e'.trans e),ready.trans (f'.trans f),(first.append second).append third⟩
  rw [mem];exact kept.keep ((QueueFrame.refl _ _ _).push a 649)

theorem drop_disabled_stage (e : Entry s exports process api rights req) (t : SetTargets s)
    (h : At s exports u 580) (held : Held s process old q 0 u.mem) (clear : u.regs.r14 = 0)
    (err : UInt32) (read : u.mem.readSize .d process.errnoAddress = err.toBitVec.zeroExtend 64)
    (get : NativeVolatile) (abi : ReleaseABI)
    (current : LoadedAt s u exports l) (area : LoadArea watch s process)
    (handler : HandlerArea watch s process) (output : IdleArea watch s) :
    ∃ tr v, DropDisabled s u exports process old q get abi tr v ∧ tr.length = 34 ∧
      Restored s v ∧ EventImage s v (nativeIdle err) ∧
      Stage watch s exports u v l ((l.advance s exports Site.allocationErrno.image).unmasked s exports) 49
        ([lookupCheck s process 580 get] ++ unmaskedChecks s process old q abi) := by
  obtain ⟨front,x,call,n,point,mem,code,ready,first⟩ := lookup_stage h e.layout e.start.setup.receive
    Site.allocationErrno 111 (by decide +kernel) (by decide +kernel) err read get current area
  obtain ⟨skip,k,jump,post⟩ := point.branch e.layout.outside 112 (by decide +kernel) 17 2 607
    (by decide +kernel) (by decide) t.disabled
  let y := x.setRip (s.rip+607)
  have keep : Held s process old q 0 y.mem := by
    change Held s process old q 0 x.mem
    rw [mem];exact held.keep ((QueueFrame.refl _ _ _).push e.layout 580)
  have branch := Stage.silent jump first.loaded area rfl k (by
    obtain ⟨rest,rfl,empty,_⟩ := jump.uncons 112 point.site (n := 0) k
    rw [List.eq_nil_of_length_eq_zero empty]
    intro o m
    obtain rfl := List.mem_singleton.mp m
    rw [show instruction 112 = ⟨.jmp (.rel 17),2⟩ by decide +kernel]
    exact ⟨rfl,rfl⟩)
  obtain ⟨body,z,run,j,site,d,value,flags,second⟩ :=
    release_disabled_stage e.layout t.toCleanupTargets post keep abi branch.loaded area handler
  have empty : z.regs.r14 = 0 := flags.trans (ready.trans clear)
  have mapped : z.regs.r13 = (UInt64.ofNat err.toNat).toBitVec := by
    rw [show z.regs.r13 = _ from value.trans code]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth]
  obtain ⟨tail,v,m,last,back,image,final⟩ := finish_idle_stage site e.start.setup.receive e.socket
    (by rw [pairSocketReady,empty];rfl) _ mapped second.loaded area output
  exact ⟨_,v,⟨front,skip,body,tail,x,y,z,rfl,call,jump,run,d.head,last⟩,
    by simp [n,k,j,m],back,image,((first.append branch).append second).append final⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
