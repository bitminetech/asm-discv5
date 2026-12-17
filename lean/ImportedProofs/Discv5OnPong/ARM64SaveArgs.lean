import ImportedProofs.Discv5OnPong.ARM64FrameA
import ImportedProofs.Discv5OnPong.ARM64FrameC
import ImportedProofs.Discv5OnPong.ARM64FrameB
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

theorem Guard.follow (g : Guard initial s)
    (same : t.mem = s.mem) : Guard initial t := by
  unfold Guard at *
  rw [same]
  exact g

theorem saveSeq_rule (o : Start l i d code initial)
    (w : Inv l i d code initial .saveSeq s) (guard : Guard initial s) :
    Total (Step c) (Audit c) (.body .saveSeq) s (Inv l i d code initial .loadId) := by
  obtain ⟨h,clean,full,decoded,value⟩ := w
  obtain ⟨path,cursor⟩ := takeSeq_run o.entry (h.cursor o guard)
  have step := travel_takeSeq initial.pc s
  have pins := step.pins h cursor.pc
  apply local_step path (by intro e; cases e)
  exact ⟨pins,by rw [step.data]; exact clean,
    full,decoded,
    value⟩

theorem saveRequest_rule (o : Start l i d code initial)
    (w : Inv l i d code initial .saveRequest s) (guard : Guard initial s) :
    Total (Step c) (Audit c) (.body .saveRequest) s (Inv l i d code initial .ipField) := by
  obtain ⟨h,clean,selected,seq,value⟩ := w
  obtain ⟨path,cursor⟩ := takeRequest_run o.entry (h.cursor o guard)
  have step := travel_takeRequest initial.pc s
  have pins := step.pins h cursor.pc
  apply local_step path (by intro e; cases e)
  exact ⟨pins,by rw [step.data]; exact clean,
    selected,seq,
    value⟩

end Discv5.OnPong.ARM64
