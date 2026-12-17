import ImportedProofs.Discv5RequestsResend.X86_64Dispatch
namespace Discv5.RequestsResend.X86_64
open RequestDispatch
open Reply (upper)
open RequestDispatch.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {a : Fin 32} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {j : Fin 32}

variable {c : Driver l i a code initial}

theorem node_rule (o : Start l i a code initial)
    (w : Inv l i a code initial (.node j) s) (guard : Guard initial s)
    (host : CompareMapping auth (nodeCall initial.rip s) code) :
    Total (Step c) (Audit auth c) (.node j) s (Inv l i a code initial (.nodeResult j)) := by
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
    (host : CompareMapping auth (endpointCall initial.rip s) code) :
    Total (Step c) (Audit auth c) (.endpoint j) s (Inv l i a code initial (.endpointResult j)) := by
  obtain ⟨h,round⟩ := w
  have hold := h.holds o
  obtain ⟨en,args⟩ := endpoint_entry o.space hold h.peer host
  apply invoke_endpoint o h guard en
  intro t ys run
  obtain ⟨back,saved,frame,value⟩ := endpoint_test o.space hold args en run
  rw [round.scan.pair (off := 72) (by decide)] at value
  exact ⟨(call_stable o.space frame).actions,h.resume back saved (call_text o.space frame),
    round.push frame,value⟩


end Discv5.RequestsResend.X86_64
