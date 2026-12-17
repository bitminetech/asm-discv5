import ImportedProofs.Discv5RequestsResend.ARM64Cross
namespace Discv5.RequestsResend.ARM64
open RequestDispatch
open RequestDispatch.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

set_option maxRecDepth 28000
set_option maxHeartbeats 2200000

variable {s t : State} {l : Layout} {i : Input} {q : Word}
variable {base : Address}
variable {code : Address → Prop} {j : Fin 32} {w : Wire}

theorem format_entry (g : Space l i code) (h : Holding l j s) (src : Buffer l i j w s.mem)
    (mapping : RequestMessage.ARM64.DispatchMapping (messageCall base s) code) :
    RequestMessage.ARM64.Entry (messageCall base s) ∧ Buffer l i j w (messageCall base s).mem := by
  have b := src.stable g.valid (call_stable g (message_frame base g h))
  exact ⟨message_entry (message_args base h b) g mapping,b⟩

theorem format_return {xs} (g : Space l i code) (h : Holding l j s)
    (src : Buffer l i j w s.mem) (en : RequestMessage.ARM64.Entry (messageCall base s))
    (run : RequestMessage.ARM64.completed (messageCall base s) t xs) :
    Resumed s t (sitePC base 34) ∧ Holding l j t ∧
    Payload l (w.packet i) t.mem ∧ Reply.Stable l s.mem t.mem ∧
    (∀ q, Reply.loan l code q → t.mem.read8 q = s.mem.read8 q) := by
  have push := message_frame base g h
  have frame := call_stable g push
  have b := src.stable g.valid frame
  have args := message_args base h b
  obtain ⟨same,data,size,offset⟩ := message_ready args g en run b.before b.value b.valid
  have back := message_return en run
  have keep := same.stable g
  exact ⟨back,back.holds h,⟨data,size,offset⟩,
    ⟨frame.state.trans keep.state,frame.work.trans keep.work,frame.actions.trans keep.actions⟩,
    fun q hit => (same.loan g hit).trans (call_text g push q hit)⟩

variable {c : SendMessage.ARM64.Context l (w.packet i) (Reply.loan l code)}

theorem transport_entry (g : Space l i code) (h : Holding l j s)
    (origin : l.origin = .request j) (ok : w.Valid) (input : Payload l (w.packet i) s.mem)
    (dest : c.base = childPC base .send) (stop : c.stop = (sitePC base 38))
    (mapping : SendMessage.ARM64.ReplyHost (g.packet ok).valid c (sendCall base s)) :
    SendMessage.ARM64.Interface c (sendCall base s) ∧ Payload l (w.packet i) (sendCall base s).mem := by
  have push := send_frame base g h
  have payload := input.call g ok push
  exact ⟨establish (g.packet ok) h.arch dest stop (send_args base h origin)
    payload.data payload.size payload.offset mapping,payload⟩

theorem transport_return {es} (g : Space l i code) (h : Holding l j s)
    (ok : w.Valid) (input : Payload l (w.packet i) s.mem)
    (en : SendMessage.ARM64.Interface c (sendCall base s)) (run : SendMessage.ARM64.Execution c (sendCall base s) es t) :
    Resumed s t (sitePC base 38) ∧ Holding l j t ∧ t.readReg64 .x0 = l.nonce.base ∧
    Sent l (w.packet i) code s.mem t.mem ∧
    SendMessage.ARM64.Protected c (sendCall base s) es ∧ SendMessage.ARM64.RaceFree c (sendCall base s) t es := by
  have push := send_frame base g h
  have payload := input.call g ok push
  obtain ⟨out,post,safe,race⟩ := send_effect (g.packet ok) payload en run
  have back := send_return out
  exact ⟨back,back.holds h,out.value,
    post.prepend (g.packet ok) (call_stable g push) (call_text g push),safe,race⟩

end Discv5.RequestsResend.ARM64
