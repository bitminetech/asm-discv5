import Proofs.Discv5ShellReceiveMacOSX86SetPointer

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


structure ReadySet (s : Cpu) (process : ProcessView) (old : CancelState) (q : Queue)
    (p x : Val) (m : Mem) : Prop where
  queue : Held s process old q p m
  socket : m.readSize .d (sp s+152) = x
  data : ContainsBytes p x q.fd.toBitVec m (selectByte x.toNat q.fd.toNat true true)

theorem mark_both (a : Layout s process) (h : At s exports u 486)
    (held : Held s process old q 0 u.mem) (fd : u.mem.readSize .d (sp s+152) = x)
    (b : PairBounds x q.fd.toBitVec size) (space : SetSpace s process p x q.fd.toBitVec)
    (ptr : u.regs.rax = p) (zero : ContainsBytes p x q.fd.toBitVec u.mem (fun _ => 0)) :
    ∃ tr v, tr.length = 5 ∧ Segment s.rip (continuation s) u tr v ∧ At s exports v 514 ∧
      ReadySet s process old q p x v.mem ∧ v.regs.r13 = u.regs.r13 ∧
      v.regs.r14 = u.regs.r14 ∧ v.regs.r15 = u.regs.r15 := by
  obtain ⟨pre,w,k,run,point,store,regs⟩ := save_pointer a h ptr
  have data : ContainsBytes p x q.fd.toBitVec w.mem (fun _ => 0) := by
    rw [store];exact save_bytes space zero
  have first : w.mem.readSize .d (sp s + BitVec.ofNat 64 152) = x := by
    rw [store]
    exact ((Field.refl s 152 4 u.mem).store 208 .q p (by decide) (by decide) (by decide)).dword.trans fd
  have keep : Held s process old q p w.mem := by rw [store];exact saved_pointer a held p
  obtain ⟨lo,hi⟩ := bound_bytes b
  obtain ⟨mid,z,l,body,site,d,pos,e,f,g,marked⟩ :=
    mark_bit a space point markSocket (by rw [regs,ptr]) first (Nat.lt_trans b.socket b.limit) lo data
  have second := keep.keep (space.queue d)
  obtain ⟨tail,v,n,last,post,delta,_,err,ready,tick,both⟩ :=
    mark_bit a space site markQueue pos second.fd (Nat.lt_trans b.queue b.limit) hi marked
  have word := (space.field delta 152 4 (by decide)).dword.trans
    ((space.field d 152 4 (by decide)).dword.trans first)
  refine ⟨_,v,by simp [k,l,n],(run.append body).append last,post,
    ⟨second.keep (space.queue delta),word,?_⟩,by rw [err,e,regs],by rw [ready,f,regs],by rw [tick,g,regs]⟩
  intro i inside
  rw [both i inside,selectByte]
  simp only [if_true,show (0 : BitVec 8) = 0#8 by rfl,BitVec.zero_or]
  rfl

def SetRun (s u : Cpu) (exports : String → Val) (process : ProcessView) (old : CancelState)
    (q : Queue) (p x : Val) (abi : SetABI) (tr : List Access) (v : Cpu) :=
  ∃ front tail w, tr = front ++ tail ∧
    AllocateRun s u exports process old x q.fd.toBitVec abi
      (setReply s process x q.fd.toBitVec u.mem (some p) 0) front w ∧
    Segment s.rip (continuation s) w tail v

theorem set_run (a : Layout s process) (t : SetTargets s) (h : At s exports u 429)
    (held : Held s process old q 0 u.mem) (fd : u.mem.readSize .d (sp s+152) = x)
    (b : PairBounds x q.fd.toBitVec size) (space : SetSpace s process p x q.fd.toBitVec)
    (abi : SetABI) :
    ∃ tr v, SetRun s u exports process old q p x abi tr v ∧ tr.length = 20 ∧
      At s exports v 514 ∧ ReadySet s process old q p x v.mem ∧
      v.regs.r13 = u.regs.r13 ∧ v.regs.r14 = u.regs.r14 ∧ v.regs.r15 = high x q.fd.toBitVec := by
  obtain ⟨front,w,run,k,point,keep,_,word,ptr,e,f,g,zero⟩ := got_set a t h held fd b space abi
  obtain ⟨tail,v,n,path,post,ready,err,flags,tick⟩ := mark_both a point keep word b space ptr zero
  exact ⟨_,v,⟨front,tail,w,rfl,run,path⟩,by simp [k,n],post,ready,err.trans e,flags.trans f,tick.trans g⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
