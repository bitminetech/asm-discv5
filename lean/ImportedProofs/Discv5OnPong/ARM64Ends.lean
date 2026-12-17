import ImportedProofs.Discv5OnPong.ARM64Invariant
namespace Discv5.OnPong.ARM64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {n j : Nat} {q : Address}

variable {c : Driver l i d code initial}

theorem enter_rule (o : Start l i d code initial) :
    Total (Step c) (Audit c) (.body .enter) initial (Inv l i d code initial .idSize) := by
  have cur : Cursor initial 7 (pushed initial 6) :=
    ⟨(setup_cursor initial).1,o.entry.running,caller_image_after_pushes (bytes := savedBytes initial 6)
      o.entry (by rw [saved_length])⟩
  have sp := (setup_cursor initial).2.1
  exact local_step (o.initial_path.append (setup_call o.entry cur)) (by intro e; cases e)
    ⟨⟨rfl,sp.trans o.sp,o.work,rfl,o.entry.running,fun _ _ => rfl⟩,o.save.same o.envelope,o.work⟩

theorem leave_rule (o : Start l i d code initial) (w : Inv l i d code initial .leave s)
    (guard : Guard initial s)
    (read : ∀ q, (stack initial).Contains q → s.mem.canRead q 1 = true) :
    Total (Step c) (Audit c) (.body .leave) s (Inv l i d code initial .returned) := by
  obtain ⟨pin,done⟩ := w
  obtain ⟨t,path,mem,abi,_⟩ := leave o pin guard read
  have same : t.mem = s.mem := by rw [mem]
  exact local_step path (fun _ => same) ⟨abi,by rw [same]; exact done⟩

end Discv5.OnPong.ARM64
