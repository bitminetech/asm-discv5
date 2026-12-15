import Proofs.Discv5ShellReceiveMacOSX86SetRun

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

variable {fd : Val} {bytes : Nat → BitVec 8}


theorem ContainsBytes.push (h : ContainsBytes p x y m bytes) (b : SetSpace s process p x y) (pc : Nat) :
    ContainsBytes p x y (pushed s pc m) bytes := by
  intro i hi
  have sep : WordApart (sp s-8) (p+BitVec.ofNat 64 i) :=
    fun j hj eq => b.link 0 (by decide) j hj i hi eq.symm
  exact (sep.read m (s.rip + BitVec.ofNat 64 (pc+5))).trans (h i hi)

theorem ReadySet.push (h : ReadySet s process old q p x m) (a : Layout s process)
    (b : SetSpace s process p x q.fd.toBitVec) (pc : Nat) :
    ReadySet s process old q p x (pushed s pc m) :=
  ⟨h.queue.keep ((QueueFrame.refl _ _ _).push a pc),
    ((Field.refl s 152 4 _).push pc (by decide)).dword.trans h.socket,h.data.push b pc⟩

def waitSet (p x y : Val) : NativeRequest :=
  .select (UInt32.ofNat (selectWidth x.toNat y.toNat)) p 0 0 0

theorem wait_width (b : PairBounds x y size) :
    UInt32.ofBitVec ((Value.trunc .d (high x y + 1)).truncate 32) =
      UInt32.ofNat (selectWidth x.toNat y.toNat) := by
  rw [Cleanup.descriptor_low]
  have bound := (select_bounds b.socket b.queue b.limit).2.1
  unfold selectWidth at *
  apply UInt32.toBitVec_inj.mp
  change (high x y + 1).truncate 32 = BitVec.ofNat 32 (max x.toNat y.toNat + 1)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate,BitVec.toNat_setWidth,BitVec.toNat_add,high_nat,BitVec.toNat_ofNat,
    show (1 : Val).toNat = 1 by rfl]
  omega

theorem select_args (a : Layout s process) (h : At s exports u 528)
    (ready : ReadySet s process old q p x u.mem) (b : PairBounds x q.fd.toBitVec size)
    (tick : u.regs.r15 = high x q.fd.toBitVec) :
    ∃ tr v, tr.length = 5 ∧ Segment s.rip (continuation s) u tr v ∧ At s exports v 547 ∧
      v.mem = u.mem ∧ v.regs.r13 = u.regs.r13 ∧ v.regs.r14 = u.regs.r14 ∧
      stackRequest .select v = waitSet p x q.fd.toBitVec := by
  obtain ⟨tr,k,run⟩ := (select_block h).run a.outside
  have eff := select_arguments u h.live
  dsimp only at eff
  rw [show u.regs.rsp = sp s from h.stack,ready.queue.handler.pointer,tick] at eff
  obtain ⟨dest,mem,count,ptr,wr,ex,time⟩ := eff
  obtain ⟨live,df,stack,socket,event,err,flags⟩ := select_frame u h.live
  have f : Pure u (selectArgs u) 19 (selectArgs u).regs := ⟨live,df,mem,dest,rfl⟩
  refine ⟨tr,_,k,run,f.advance h stack socket event,mem,err,flags,?_⟩
  simp only [stackRequest,request,count,ptr,wr,ex,time,waitSet,wait_width b]

def ToSelect (s u : Cpu) (exports : String → Val) (process : ProcessView) (old : CancelState)
    (q : Queue) (p x : Val) (abi : SetABI) (enable : NativeVolatile) (tr : List Access) (v : Cpu) :=
  ∃ front mid tail w z, tr = front ++ mid ++ tail ∧ SetRun s u exports process old q p x abi front w ∧
    RestoreRun s w exports process afterBitmap old enable mid z ∧ Segment s.rip (continuation s) z tail v

theorem to_select (a : Layout s process) (t : SetTargets s) (h : At s exports u 429)
    (held : Held s process old q 0 u.mem) (fd : u.mem.readSize .d (sp s+152) = x)
    (b : PairBounds x q.fd.toBitVec size) (space : SetSpace s process p x q.fd.toBitVec)
    (abi : SetABI) (enable : NativeVolatile) :
    ∃ tr v, ToSelect s u exports process old q p x abi enable tr v ∧ tr.length = 29 ∧
      At s exports v 547 ∧ ReadySet s process old q p x v.mem ∧
      v.regs.r13 = u.regs.r13 ∧ v.regs.r14 = u.regs.r14 ∧
      stackRequest .select v = waitSet p x q.fd.toBitVec := by
  obtain ⟨front,w,run,n,point,ready,e,f,g⟩ := set_run a t h held fd b space abi
  obtain ⟨mid,z,call,k,site,mem,err,flags,tick⟩ := restore point a afterBitmap ready.queue.saved enable
  have data : ReadySet s process old q p x z.mem := by rw [mem];exact ready.push a space 523
  obtain ⟨tail,v,j,body,post,same,code,word,args⟩ := select_args a site data b (tick.trans g)
  exact ⟨_,v,⟨front,mid,tail,w,z,rfl,run,call,body⟩,by simp [n,k,j],post,by rw [same];exact data,
    code.trans (err.trans e),word.trans (flags.trans f),args⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
