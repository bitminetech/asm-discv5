import Proofs.Discv5ShellReceiveMacOSX86ArmArguments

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


open Discv5.Bucket.X86_64 (read_write_word)

theorem receipt_frame (a : Layout s process) (e : Kevent64Receipt) (m : Mem) :
    Delta s process m (Kevent64Receipt.store e m (sp s+64)) ∧
    (Kevent64Receipt.store e m (sp s+64)).readSize .q (sp s+80) = e.data := by
  have start := Delta.refl s process m
  have d1 := start.store a 64 .q e.ident (by decide)
  have d2 := d1.store a 72 .w (e.filter.zeroExtend 64) (by decide)
  have d3 := d2.store a 74 .w (e.flags.zeroExtend 64) (by decide)
  have d4 := d3.store a 76 .d (e.fflags.zeroExtend 64) (by decide)
  have d5 := d4.store a 80 .q e.data (by decide)
  have d6 := d5.store a 88 .q e.userData (by decide)
  have d7 := d6.store a 96 .q e.ext0 (by decide)
  have d8 := d7.store a 104 .q e.ext1 (by decide)
  let pre := (((m.writeSize .q (sp s+64) e.ident).writeSize .w
    (sp s+72) (e.filter.zeroExtend 64)).writeSize .w
    (sp s+74) (e.flags.zeroExtend 64)).writeSize .d (sp s+76) (e.fflags.zeroExtend 64)
  have h := Field.refl s 80 8 (pre.writeSize .q (sp s+80) e.data)
  have u := h.store 88 .q e.userData (by decide) (by decide) (by decide)
  have x := u.store 96 .q e.ext0 (by decide) (by decide) (by decide)
  have y := x.store 104 .q e.ext1 (by decide) (by decide) (by decide)
  simp only [Kevent64Receipt.store,BitVec.add_assoc,BitVec.reduceAdd]
  exact ⟨d8,y.word.trans (read_write_word _ _ _)⟩

structure RegisterOutput (reg : Registration origin due) where
  value : Val
  low : reg.result = some (value.truncate 32)

def registerMemory (s : Cpu) (p : ProcessView) (m : Mem) : Registration origin due → Mem
  | .systemError err _ => setErrno p m err
  | .receiptError err _ =>
    Kevent64Receipt.store (registrationReceipt (err.toBitVec.zeroExtend 64)) m (sp s+64)
  | .queued .. | .active .. => Kevent64Receipt.store (registrationReceipt 0) m (sp s+64)

def registerReply (s : Cpu) (p : ProcessView) (m : Mem) (result : RegisterOutput reg) : Return :=
  ⟨result.value,registerMemory s p (pushed s 304 m) reg⟩

theorem register_model (s : Cpu) (p : ProcessView) (m : Mem) (result : RegisterOutput reg) :
    ∃ canonical, registrationReturn p (pushed s 304 m) (sp s+64) reg = some canonical ∧
      (registerReply s p m result).memory = canonical.memory ∧
      (registerReply s p m result).value.truncate 32 = canonical.value.truncate 32 := by
  have word := result.low
  cases reg <;> refine ⟨_,rfl,rfl,?_⟩ <;> exact (Option.some.inj word).symm

theorem register_delta (a : Layout s process) (m : Mem) (reg : Registration origin due) :
    Delta s process m (registerMemory s process (pushed s 304 m) reg) := by
  have d := (Delta.refl s process m).push a 304
  have extend (e : Kevent64Receipt) :
      Delta s process m (Kevent64Receipt.store e (pushed s 304 m) (sp s+64)) := by
    have f := (receipt_frame a e (pushed s 304 m)).1
    exact ⟨d.outside.trans f.outside,
      fun i j l h => (d.queue.localArea i j l h).trans (f.queue.localArea i j l h),
      f.queue.thread.trans d.queue.thread⟩
  cases reg with
  | systemError err _ => exact d.errno a err
  | receiptError err _ => exact extend (registrationReceipt (err.toBitVec.zeroExtend 64))
  | queued | active => exact extend (registrationReceipt 0)

end Timer

end Discv5.ShellReceive.MacOS.X86_64
