import Proofs.Discv5ShellReceiveMacOSX86BindingWrites

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

open Discv5.ShellReceive.MacOSWait (WaitPlan)

namespace Binding

def SameReply (r v : Return) := r.value = v.value ∧ SameBytes r.memory v.memory

theorem cancel_reply (edits : ByteEdits) (p : Val) (old : UInt32)
    (process : ProcessView) (safe : ∀ w ∈ edits, ApartBytes p w.1 4)
    {m n : Mem} (pre : SameBytes (overlay edits m) n) :
    SameReply (replyWith edits (setCancelReturn process m p old))
      (setCancelReturn process n p old) := by
  refine ⟨rfl,?_⟩
  unfold setCancelReturn
  split
  · exact pre
  · change SameBytes (overlay edits (m.writeN p (old.toBitVec.zeroExtend 64) 4))
      (n.writeN p (old.toBitVec.zeroExtend 64) 4)
    rw [← overlay_write _ _ _ _ _ safe]
    exact pre.writeN _ _ _

theorem poll_reply (edits : ByteEdits) (stack : Val) (r : PollOutput)
    (process : ProcessView) (safe : ∀ w ∈ edits, NativePollApart process stack w.1)
    (pre : SameBytes (overlay edits s.mem) t.mem) :
    SameReply (replyWith edits (r.apply process stack s)) (r.apply process stack t) := by
  refine ⟨rfl,?_⟩
  let f := r.flags.toBitVec.zeroExtend 64
  let e := r.errno.toBitVec.zeroExtend 64
  change SameBytes (overlay edits ((s.mem.writeN (stack+158) f 2).writeN process.errnoAddress e 4))
    ((t.mem.writeN (stack+158) f 2).writeN process.errnoAddress e 4)
  rw [← overlay_write _ _ _ _ _ (fun w hw => (safe w hw).2),
    ← overlay_write _ _ _ _ _ (fun w hw => (safe w hw).1)]
  exact (pre.writeN _ _ _).writeN _ _ _

theorem SameReply.poll {mode : WaitPlan} {poll : SocketPoll mode} {process : ProcessView}
    {stack : Val} {r v : Return} (eq : SameReply r v) (valid : PollResponse poll process stack s v) :
    PollResponse poll process stack s r := by
  refine ⟨fun a h => (eq.2 a).trans (valid.1 a h),?_⟩
  have flag : r.memory.readSize .w (stack+158) = v.memory.readSize .w (stack+158) :=
    Mem.readN_congr _ _ _ 2 (fun _ _ => eq.2 _)
  have err : r.memory.readSize .d process.errnoAddress = v.memory.readSize .d process.errnoAddress :=
    Mem.readN_congr _ _ _ 4 (fun _ _ => eq.2 _)
  rw [eq.1,flag,err]
  exact valid.2

end Binding

end Discv5.ShellReceive.MacOS.X86_64
