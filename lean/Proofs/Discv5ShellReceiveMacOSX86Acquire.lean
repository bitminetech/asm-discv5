import Proofs.Discv5ShellReceiveMacOSX86TimerBranch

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


structure QueueOutput where
  value : Val
  errno : UInt32

def QueueOutput.failed (r : QueueOutput) :=
  Value.trunc .d r.value = 0xffffffff ∧ validError .macos r.errno

def QueueOutput.opened (r : QueueOutput) (q : Queue) :=
  Value.trunc .d r.value = q.fd.toBitVec ∧ q.fd.toNat < 2^31

def QueueOutput.dest (r : QueueOutput) : Nat := if r.value.getLsbD 31 then 664 else 98

theorem QueueOutput.error {r : QueueOutput} (failed : r.failed) : r.dest = 664 := by
  unfold dest
  rw [poll_sign,failed.1];rfl

theorem QueueOutput.ok {r : QueueOutput} {q : Queue} (opened : r.opened q) : r.dest = 98 := by
  unfold dest
  rw [poll_sign,opened.1,BitVec.getLsbD]
  have high : q.fd.toBitVec.toNat / 2^31 = 0 := Nat.div_eq_of_lt opened.2
  rw [Nat.testBit,Nat.shiftRight_eq_div_pow,high];rfl

structure AcquireABI where
  disable : NativeVolatile
  queue : NativeVolatile

def queueReturn (s u : Cpu) (p : ProcessView) (r : QueueOutput) : Return :=
  ⟨r.value,setErrno p (pushed s 85 u.mem) r.errno⟩

def queueMemory (s u : Cpu) (p : ProcessView) (old : CancelState) (r : QueueOutput) :=
  setErrno p (pushed s 85 ((pushed s 80 u.mem).writeSize .d (sp s+168)
    ((cancelWord old).toBitVec.zeroExtend 64))) r.errno

def AcquireRun (s u : Cpu) (exports : String → Val) (process : ProcessView)
    (old : CancelState) (abi : AcquireABI) (r : QueueOutput) (tr : List Access) (v : Cpu) :=
  ∃ start x call y tail, tr = start ++ call ++ tail ∧
    DisableRun s u exports process old abi.disable start x ∧
    Invocation s exports Site.openQueue x .queue abi.queue (queueReturn s x process r) call y ∧
    Segment s.rip (continuation s) y tail v

theorem acquire {c : ClockReply} {due : Nat} (a : Layout s process)
    (d : Decision s exports c u) (mode : waitPlan s c = .timer due)
    (valid : canonical (s.rip+664) = true) (old : CancelState) (abi : AcquireABI) (r : QueueOutput) :
    ∃ tr v, AcquireRun s u exports process old abi r tr v ∧ tr.length = 9 ∧
      At s exports v r.dest ∧ v.regs.r15.toNat = due ∧ v.regs.rax = r.value ∧
      v.mem = queueMemory s u process old r := by
  obtain ⟨start,x,setup,k,h,tick,mem⟩ := disable a d mode old abi.disable
  obtain ⟨call,y,openRun,j,post⟩ := invoke h a Site.openQueue .queue rfl abi.queue
    (queueReturn s x process r) ((pushed_frame s 85 x.mem process).errno r.errno)
  obtain ⟨tail,v,n,run,point,writes,regs⟩ := post.active.sign a.outside 22 23
    (by decide +kernel) (by decide +kernel) 566 6 664 98 (by decide +kernel)
    (by decide +kernel) (by decide) rfl valid
  have value : y.regs.rax = r.value := post.value
  unfold errorBit at point
  rw [value] at point
  exact ⟨_,v,⟨start,x,call,y,tail,rfl,setup,openRun,run⟩,by simp [k,j,n],point,
    by rw [regs,post.tick,tick],by rw [regs,value],by rw [writes,post.memory,queueReturn,mem];rfl⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
