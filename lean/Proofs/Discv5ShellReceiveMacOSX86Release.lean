import Proofs.Discv5ShellReceiveMacOSX86CallCleanup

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

variable {bitmap : Val}


structure ReleaseABI where
  disable : NativeVolatile
  close : NativeVolatile
  result : Cleanup.CloseResult
  restore : NativeVolatile

def BeforeRestore (s u : Cpu) (exports : String → Val) (p : ProcessView)
    (old : CancelState) (q : Queue) (abi : ReleaseABI) (tr : List Access) (v : Cpu) :=
  ∃ front body tail x y, tr = front ++ body ++ tail ∧ MaskRun s u exports p old abi.disable front x ∧
    Segment s.rip (continuation s) x body y ∧ DirectCall s y exports p q abi.close abi.result tail v

theorem before_restore (a : Layout s process) (t : CleanupTargets s) (h : At s exports u 598)
    (held : Held s process old q 0 u.mem) (abi : ReleaseABI) :
    ∃ tr v, BeforeRestore s u exports process old q abi tr v ∧ tr.length = 15 ∧
      At s exports v 640 ∧ Detached s process old q 0 v.mem ∧
      v.regs.r13 = u.regs.r13 ∧ v.regs.r14 = u.regs.r14 := by
  obtain ⟨front,x,call,k,point,keep,_,err,ready⟩ := mask a h held abi.disable
  obtain ⟨body,y,n,run,site,d,_,arg,e,f⟩ := unlink a point keep
  obtain ⟨tail,v,last,j,post,kept,_,e',f'⟩ := direct_call a t site d arg abi.close abi.result
  exact ⟨_,v,⟨front,body,tail,x,y,rfl,call,run,last⟩,by simp [k,n,j],post,kept,
    e'.trans (e.trans err),f'.trans (f.trans ready)⟩

def ReleaseRun (s u : Cpu) (exports : String → Val) (p : ProcessView)
    (old : CancelState) (q : Queue) (abi : ReleaseABI) (tr : List Access) (v : Cpu) :=
  ∃ front tail w, tr = front ++ tail ∧ BeforeRestore s u exports p old q abi front w ∧
    RestoreRun s w exports p afterRelease old abi.restore tail v

theorem release_run (a : Layout s process) (t : CleanupTargets s) (h : At s exports u 598)
    (held : Held s process old q 0 u.mem) (abi : ReleaseABI) :
    ∃ tr v, ReleaseRun s u exports process old q abi tr v ∧ tr.length = 19 ∧
      At s exports v 654 ∧ Detached s process old q 0 v.mem ∧
      v.regs.r13 = u.regs.r13 ∧ v.regs.r14 = u.regs.r14 := by
  obtain ⟨front,w,run,k,point,d,err,ready⟩ := before_restore a t h held abi
  obtain ⟨tail,v,last,j,post,mem,e,f,_⟩ := restore point a afterRelease d.saved abi.restore
  refine ⟨_,v,⟨front,tail,w,rfl,run,last⟩,by simp [k,j],post,?_,e.trans err,f.trans ready⟩
  rw [mem]; exact d.keep ((QueueFrame.refl _ _ _).push a 649)

def ReleaseIdle (s u : Cpu) (exports : String → Val) (p : ProcessView)
    (old : CancelState) (q : Queue) (abi : ReleaseABI) (tr : List Access) (v : Cpu) :=
  ∃ front tail w, tr = front ++ tail ∧ ReleaseRun s u exports p old q abi front w ∧
    w.mem.readSize .q (p.thread+8) = q.previousHandler.toBitVec ∧
    Segment s.rip (continuation s) w tail v

theorem release_idle (e : Entry s exports process api rights req) (t : CleanupTargets s)
    (h : At s exports u 598) (held : Held s process old q 0 u.mem) (abi : ReleaseABI)
    (empty : u.regs.r14 = 0) (code : UInt32) (value : u.regs.r13 = code.toBitVec.zeroExtend 64) :
    ∃ tr v, ReleaseIdle s u exports process old q abi tr v ∧ tr.length = 34 ∧
      Restored s v ∧ EventImage s v (nativeIdle code) := by
  obtain ⟨front,w,run,k,point,d,err,ready⟩ := release_run e.layout t h held abi
  have mapped : w.regs.r13 = (UInt64.ofNat code.toNat).toBitVec := by
    rw [err,value]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth]
  obtain ⟨tail,v,j,last,back,event⟩ := finish_idle point e.start.setup.receive e.socket
    (by rw [pairSocketReady,ready,empty];rfl) _ mapped
  exact ⟨_,v,⟨front,tail,w,rfl,run,d.head,last⟩,by simp [k,j],back,event⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
