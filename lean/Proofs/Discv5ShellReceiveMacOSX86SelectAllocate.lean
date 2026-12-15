import Proofs.Discv5ShellReceiveMacOSX86SetSpace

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


theorem alloc_test (a : Layout s process) (h : At s exports u 481)
    (bad : canonical (s.rip+580) = true) :
    ∃ tr v, tr.length = 2 ∧ Segment s.rip (continuation s) u tr v ∧
      At s exports v (if u.regs.rax = 0 then 580 else 486) ∧ v.mem = u.mem ∧ v.regs = u.regs := by
  have test := h.retire a.outside 87 (by decide +kernel)
    ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩ (by decide +kernel)
  rw [test_retired _ _ _ _ h.live] at test
  have f : Pure u (testRet u .q .rax 3) 3 u.regs := ⟨h.live,rfl,rfl,rfl,rfl⟩
  have cond : Cc.e.eval (testRet u .q .rax 3).flags = decide (u.regs.rax = 0) := by
    have full (v : Val) : Value.trunc .q v = v := BitVec.and_allOnes
    simp [testRet,Regs.get,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,full]
    by_cases zero : u.regs.rax = 0#64 <;> simp [zero]
  obtain ⟨tail,k,body,post⟩ := (f.advance h rfl rfl rfl).jump a.outside 88 (by decide +kernel)
    .e 94 2 580 486 (by decide +kernel) (by decide) rfl bad _ cond
  have dest : (if decide (u.regs.rax = 0) then 580 else (486 : Nat)) =
      (if u.regs.rax = 0 then 580 else 486) := by simp
  rw [← dest]
  exact ⟨_,_,by simp [k],test.append body,post,rfl,rfl⟩

structure SetABI where
  guard : NativeVolatile
  allocate : NativeVolatile

def allocMem (s : Cpu) (m : Mem) := pushed s 476 (pushed s 433 m)

def AllocateRun (s u : Cpu) (exports : String → Val) (process : ProcessView) (old : CancelState)
    (x y : Val) (abi : SetABI) (reply : Return) (tr : List Access) (v : Cpu) :=
  ∃ front call tail w z, tr = front ++ call ++ tail ∧
    SelectEnter s u exports process old abi.guard front w ∧
    Invocation s exports Site.allocate w (allocRequest x y) abi.allocate reply call z ∧
    Segment s.rip (continuation s) z tail v

theorem allocate (a : Layout s process) (h : At s exports u 429)
    (held : Held s process old q 0 u.mem) (fd : u.mem.readSize .d (sp s+152) = x)
    (b : PairBounds x q.fd.toBitVec size) (bad : canonical (s.rip+580) = true)
    (abi : SetABI) (reply : Return) (delta : Protect s exports (allocMem s u.mem) reply.memory) :
    ∃ tr v, AllocateRun s u exports process old x q.fd.toBitVec abi reply tr v ∧ tr.length = 15 ∧
      At s exports v (if reply.value = 0 then 580 else 486) ∧ v.mem = reply.memory ∧
      v.regs.rax = reply.value ∧ v.regs.r13 = u.regs.r13 ∧ v.regs.r14 = u.regs.r14 ∧
      v.regs.r15 = high x q.fd.toBitVec := by
  obtain ⟨front,w,run,n,point,_,mem,e,f,tick,args⟩ := select_enter a h held fd b abi.guard
  have safe : Protect s exports w.mem reply.memory := by
    rw [mem]
    exact (Protect.frame a (pushed_frame s 476 _ process)).trans delta
  obtain ⟨call,z,body,k,post⟩ := protected_call point a Site.allocate _ args abi.allocate reply safe
  obtain ⟨tail,v,l,branch,site,same,regs⟩ := alloc_test a post.active bad
  rw [post.value] at site
  exact ⟨_,v,⟨front,call,tail,w,z,rfl,run,body,branch⟩,by simp [n,k,l],site,
    same.trans post.memory,by rw [regs,post.value],by rw [regs,post.error,e],
    by rw [regs,post.ready,f],by rw [regs,post.tick,tick]⟩

def setReply (s : Cpu) (process : ProcessView) (x y : Val) (m : Mem) (p : Option Val) (err : UInt32) :=
  allocateSetReturn process (allocMem s m) p (bitmapBytes x y) err

theorem alloc_kept (a : Layout s process) (m : Mem) :
    QueueFrame s process m (allocMem s m) :=
  ((QueueFrame.refl s process m).push a 433).push a 476

theorem alloc_read (s : Cpu) (m : Mem) :
    (allocMem s m).readSize .d (sp s+152) = m.readSize .d (sp s+152) :=
  (((Field.refl s 152 4 m).push 433 (by decide)).push 476 (by decide)).dword

end Timer

end Discv5.ShellReceive.MacOS.X86_64
