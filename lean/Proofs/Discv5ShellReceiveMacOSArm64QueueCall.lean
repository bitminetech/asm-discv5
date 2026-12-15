import Proofs.Discv5ShellReceiveMacOSArm64Disable

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive.MacOSQueue (CancelState)

namespace Timer

variable {c : Context} {s t u : State}

open Discv5.ShellReceive (validError)
open Discv5.ShellReceive.MacOSQueue (Queue)

structure QueueOutput where
  value : Address
  errno : UInt32

def QueueOutput.failure (r : QueueOutput) := (pollWord r.value).getLsbD 31

def QueueOutput.failed (r : QueueOutput) :=
  pollWord r.value = 0xffffffff ∧ validError .macos r.errno

def QueueOutput.opened (r : QueueOutput) (queue : Queue) :=
  pollWord r.value = queue.fd.toBitVec ∧ queue.fd.toNat < 2^31

theorem QueueOutput.sign {r : QueueOutput} (h : r.failed) : r.failure = true := by
  rw [failure,h.1]; decide

theorem QueueOutput.nonnegative {r : QueueOutput} {q : Queue} (h : r.opened q) :
    r.failure = false := by
  rw [failure,h.1]
  apply Nat.testBit_lt_two_pow
  exact h.2

def QueueOutput.reply (r : QueueOutput) (c : Context) (s : State) : ServiceReturn :=
  ⟨r.value,s.mem.write32 c.process.errnoAddress r.errno.toBitVec⟩

def queueSign : Instr := .tbz .W32 true .x0 31 464

def queueDest (r : QueueOutput) := if r.failure then 161 else 46

theorem queue_test (h : Active c s) (pc : s.pc = sitePC c.base 45)
    (r : QueueOutput) (val : s.readReg64 .x0 = r.value) :
    Segment c.base c.stop s [observe queueSign s] (s.setPC (sitePC c.base (queueDest r))) := by
  have step := h.step pc queueSign (by decide) (by decide +kernel)
  have sign : (linkedProgram c.base).evalInst queueSign s =
      if (s.readReg .W32 .x0).getLsbD 31 then s.setPC (s.pc + 464) else s.advancePC := by
    simp [queueSign, Program.evalInst, execInstWithSvc, State.readReg, State.readReg32,
      BitVec.zeroExtend, BitVec.truncate]
  have test : s.readReg .W32 .x0 = pollWord r.value := by rw [← val]; rfl
  rw [sign,test] at step
  unfold queueDest QueueOutput.failure
  split
  · rename_i x
    rw [if_pos x,pc] at step
    simpa [sitePC,BitVec.add_assoc] using step
  · rename_i x
    rw [if_neg x,State.advancePC,pc] at step
    simpa [sitePC,BitVec.add_assoc] using step

def QueueRun (c : Context) (s : State) (r : QueueOutput) (abi : ABICompletion)
    (trace : List Observation) (t : State) :=
  ∃ stub v, trace = [observe (invocationInstruction Service.openQueue.image) s] ++ stub ++
        [observe queueSign v] ∧
    Invocation c Service.openQueue s (.common .queue) abi (r.reply c s) stub v ∧
    Segment c.base c.stop v [observe queueSign v] t

theorem queue_call (a : Area c) (h : Active c s) (pc : s.pc = sitePC c.base 44)
    (r : QueueOutput) (abi : ABICompletion) :
    ∃ trace t, QueueRun c s r abi trace t ∧ trace.length = 5 ∧ Active c t ∧
      t.pc = sitePC c.base (queueDest r) ∧ Kept s t ∧ t.readReg64 (.gpr 24) = s.readReg64 (.gpr 24) ∧
      t.mem = s.mem.write32 c.process.errnoAddress r.errno.toBitVec ∧
      t.readReg64 .x0 = r.value := by
  obtain ⟨stub,v,n,call,post⟩ :=
    invoke Service.openQueue h pc (.common .queue) rfl abi (r.reply c s)
  have active := h.post post (h.loans.word a.errno _)
  have test := queue_test active post.pc r post.value
  let t := v.setPC (sitePC c.base (queueDest r))
  have f : Frame v t := ⟨rfl,Kept.of_regs rfl,rfl⟩
  refine ⟨_,t,⟨stub,v,rfl,call,test⟩,?_,active.keep f post.active,rfl,post.args.trans f.args,post.tick,
    post.memory,post.value⟩
  simp [n]

end Timer

end Discv5.ShellReceive.MacOS.ARM64
