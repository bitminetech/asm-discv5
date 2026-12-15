import Proofs.Discv5ShellReceiveMacOSX86SelectAllocate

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

variable {poll : PairPollResult due origin} {socket flags : BitVec 16}


open Discv5.ShellReceive (Event)
variable {event : Event}

open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellReceive (received)
variable {g : Grants} {table : DescriptorTable}

variable {p x y : Val} {size : Nat}


structure SetTargets (s : Cpu) : Prop extends CleanupTargets s where
  failure : canonical (s.rip+580) = true
  disabled : canonical (s.rip+607) = true

def DisabledRun (s u : Cpu) (exports : String → Val) (p : ProcessView) (old : CancelState)
    (q : Queue) (abi : ReleaseABI) (tr : List Access) (v : Cpu) :=
  ∃ pre call tail x y, tr = pre ++ call ++ tail ∧ Segment s.rip (continuation s) u pre x ∧
    DirectCall s x exports p q abi.close abi.result call y ∧
    RestoreRun s y exports p afterRelease old abi.restore tail v

theorem release_disabled (a : Layout s process) (t : CleanupTargets s) (h : At s exports u 607)
    (held : Held s process old q 0 u.mem) (abi : ReleaseABI) :
    ∃ tr v, DisabledRun s u exports process old q abi tr v ∧ tr.length = 15 ∧
      At s exports v 654 ∧ Detached s process old q 0 v.mem ∧
      v.regs.r13 = u.regs.r13 ∧ v.regs.r14 = u.regs.r14 := by
  obtain ⟨body,x,n,run,site,d,_,arg,e,f⟩ := unlink a h held
  obtain ⟨call,y,last,j,post,kept,_,e',f'⟩ := direct_call a t site d arg abi.close abi.result
  obtain ⟨tail,v,path,k,point,mem,err,ready,_⟩ := restore post a afterRelease kept.saved abi.restore
  refine ⟨_,v,⟨body,call,tail,x,y,rfl,run,last,path⟩,by simp [n,j,k],point,?_,
    err.trans (e'.trans e),ready.trans (f'.trans f)⟩
  rw [mem];exact kept.keep ((QueueFrame.refl _ _ _).push a 649)

def DropDisabled (s u : Cpu) (exports : String → Val) (p : ProcessView) (old : CancelState)
    (q : Queue) (get : NativeVolatile) (abi : ReleaseABI) (tr : List Access) (v : Cpu) :=
  ∃ front skip body tail x y z, tr = front ++ skip ++ body ++ tail ∧
    LookupRun s u exports p Site.allocationErrno get front x ∧
    Segment s.rip (continuation s) x skip y ∧ DisabledRun s y exports p old q abi body z ∧
    z.mem.readSize .q (p.thread+8) = q.previousHandler.toBitVec ∧
    Segment s.rip (continuation s) z tail v

theorem drop_disabled (e : Entry s exports process api rights req) (t : SetTargets s)
    (h : At s exports u 580) (held : Held s process old q 0 u.mem) (clear : u.regs.r14 = 0)
    (err : UInt32) (read : u.mem.readSize .d process.errnoAddress = err.toBitVec.zeroExtend 64)
    (get : NativeVolatile) (abi : ReleaseABI) :
    ∃ tr v, DropDisabled s u exports process old q get abi tr v ∧ tr.length = 34 ∧
      Restored s v ∧ EventImage s v (nativeIdle err) := by
  obtain ⟨front,x,call,n,point,mem,code,ready⟩ := lookup h e.layout e.start.setup.receive
    Site.allocationErrno 111 (by decide +kernel) (by decide +kernel) err read get
  obtain ⟨skip,k,jump,post⟩ := point.branch e.layout.outside 112 (by decide +kernel) 17 2 607
    (by decide +kernel) (by decide) t.disabled
  let y := x.setRip (s.rip+607)
  have keep : Held s process old q 0 y.mem := by
    change Held s process old q 0 x.mem
    rw [mem];exact held.keep ((QueueFrame.refl _ _ _).push e.layout 580)
  obtain ⟨body,z,run,j,site,d,value,flags⟩ :=
    release_disabled e.layout t.toCleanupTargets post keep abi
  have empty : z.regs.r14 = 0 := flags.trans (ready.trans clear)
  have mapped : z.regs.r13 = (UInt64.ofNat err.toNat).toBitVec := by
    rw [show z.regs.r13 = _ from value.trans code]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth]
  obtain ⟨tail,v,l,last,back,image⟩ := finish_idle site e.start.setup.receive e.socket
    (by rw [pairSocketReady,empty];rfl) _ mapped
  exact ⟨_,v,⟨front,skip,body,tail,x,y,z,rfl,call,jump,run,d.head,last⟩,
    by simp [n,k,j,l],back,image⟩

def NoSet (s u : Cpu) (exports : String → Val) (p : ProcessView) (old : CancelState) (q : Queue)
    (x : Val) (err : UInt32) (choice : SetABI) (get : NativeVolatile) (abi : ReleaseABI)
    (tr : List Access) (v : Cpu) :=
  ∃ front tail w, tr = front ++ tail ∧
    AllocateRun s u exports p old x q.fd.toBitVec choice (setReply s p x q.fd.toBitVec u.mem none err) front w ∧
    DropDisabled s w exports p old q get abi tail v

theorem no_set (e : Entry s exports process api rights req) (t : SetTargets s)
    (h : At s exports u 429) (held : Held s process old q 0 u.mem)
    (fd : u.mem.readSize .d (sp s+152) = x) (b : PairBounds x q.fd.toBitVec size)
    (clear : u.regs.r14 = 0) (err : UInt32) (choice : SetABI) (get : NativeVolatile) (abi : ReleaseABI) :
    ∃ tr v, NoSet s u exports process old q x err choice get abi tr v ∧ tr.length = 49 ∧
      Restored s v ∧ EventImage s v (nativeIdle err) := by
  let reply := setReply s process x q.fd.toBitVec u.mem none err
  have frame : Protect s exports (allocMem s u.mem) reply.memory :=
    Protect.frame e.layout ((Preserves.refl s process _).errno err)
  obtain ⟨front,w,run,k,point,mem,_,_,ready,_⟩ := allocate e.layout h held fd b t.failure choice reply frame
  have keep : Held s process old q 0 w.mem := by
    rw [mem]; exact held.keep ((alloc_kept e.layout _).errno e.layout err)
  have read : w.mem.readSize .d process.errnoAddress = err.toBitVec.zeroExtend 64 := by
    rw [mem];exact read_errno _ _ err
  obtain ⟨tail,v,last,n,back,image⟩ :=
    drop_disabled e t point keep (ready.trans clear) err read get abi
  exact ⟨_,v,⟨front,tail,w,rfl,run,last⟩,by simp [k,n],back,image⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
