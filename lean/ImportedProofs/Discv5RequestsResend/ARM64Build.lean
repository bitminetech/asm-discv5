import ImportedProofs.Discv5RequestsResend.ARM64Dispatch
namespace Discv5.RequestsResend.ARM64
open RequestDispatch
open Reply (upper)
open RequestDispatch.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {a : Fin 32} {code : Address → Prop}
variable {initial s t : State}
variable {j : Fin 32}

variable {c : Driver l i a code initial}

theorem node_rule (o : Start l i a code initial)
    (w : Inv l i a code initial (.node j) s) (guard : Guard initial s)
    (host : CompareMapping (nodeCall initial.pc s) code) :
    Total (Step c) (Audit c) (.node j) s (Inv l i a code initial (.nodeResult j)) := by
  obtain ⟨h,round⟩ := w
  have hold := h.holds o
  obtain ⟨en,args⟩ := node_entry o.space hold h.peer host
  apply invoke_node o h guard en
  intro t ys run
  obtain ⟨back,saved,frame,value⟩ := node_test o.space hold args en run
  rw [round.scan.pair (off := 0) (by decide)] at value
  exact ⟨(call_stable o.space frame).actions,h.resume back saved (call_text o.space frame),
    round.push frame,value⟩

theorem endpoint_rule (o : Start l i a code initial)
    (w : Inv l i a code initial (.endpoint j) s) (guard : Guard initial s)
    (host : CompareMapping (endpointCall initial.pc s) code) :
    Total (Step c) (Audit c) (.endpoint j) s (Inv l i a code initial (.endpointResult j)) := by
  obtain ⟨h,round⟩ := w
  have hold := h.holds o
  obtain ⟨en,args⟩ := endpoint_entry o.space hold h.peer host
  apply invoke_endpoint o h guard en
  intro t ys run
  obtain ⟨back,saved,frame,value⟩ := endpoint_test o.space hold args en run
  rw [round.scan.pair (off := 72) (by decide)] at value
  exact ⟨(call_stable o.space frame).actions,h.resume back saved (call_text o.space frame),
    round.push frame,value⟩


end Discv5.RequestsResend.ARM64
