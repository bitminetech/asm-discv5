import ImportedProofs.Discv5RequestsResend.X86_64Cross
namespace Discv5.RequestsResend.X86_64
open RequestDispatch
open RequestDispatch.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

set_option maxRecDepth 28000
set_option maxHeartbeats 2200000

variable {s t : Cpu} {l : Layout} {i : Input} {q : Word}
variable {auth : MsgFinish.X86_64.Authority}
variable {base : Address}
variable {code : Address → Prop} {j : Fin 32} {w : Wire}

theorem format_entry (g : Space l i code) (h : Holding l j s) (src : Buffer l i j w (byteView s.mem))
    (mapping : RequestMessage.X86_64.DispatchMapping auth (messageCall base s) code) :
    RequestMessage.X86_64.Entry auth (messageCall base s) ∧ Buffer l i j w (byteView (messageCall base s).mem) := by
  have b := src.stable g.valid (call_stable g (message_frame base g h))
  exact ⟨message_entry (message_args base h b) g mapping,b⟩

theorem format_return {xs} (g : Space l i code) (h : Holding l j s)
    (src : Buffer l i j w (byteView s.mem)) (en : RequestMessage.X86_64.Entry auth (messageCall base s))
    (run : RequestMessage.X86_64.completed (messageCall base s) t xs) :
    Resumed s t (sitePC base 31) ∧ Holding l j t ∧
    Payload l (w.packet i) (byteView t.mem) ∧ Reply.Stable l (byteView s.mem) (byteView t.mem) ∧
    (∀ q, Reply.loan l code q → (byteView t.mem).read8 q = (byteView s.mem).read8 q) := by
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

variable {c : SendMessage.X86_64.Context l (w.packet i) (Reply.loan l code)}

theorem transport_entry (g : Space l i code) (h : Holding l j s)
    (origin : l.origin = .request j) (ok : w.Valid) (input : Payload l (w.packet i) (byteView s.mem))
    (dest : c.base = childPC base .send) (stop : c.stop = (sitePC base 35))
    (mapping : SendMessage.X86_64.ReplyHost (g.packet ok).valid c (sendCall base s)) :
    SendMessage.X86_64.Interface c (sendCall base s) ∧ Payload l (w.packet i) (byteView (sendCall base s).mem) := by
  have push := send_frame base g h
  have payload := input.call g ok push
  exact ⟨establish (g.packet ok) h.arch dest stop (send_args base h origin)
    payload.data payload.size payload.offset mapping,payload⟩

theorem transport_return {es} (g : Space l i code) (h : Holding l j s)
    (ok : w.Valid) (input : Payload l (w.packet i) (byteView s.mem))
    (en : SendMessage.X86_64.Interface c (sendCall base s)) (run : SendMessage.X86_64.Execution c (sendCall base s) es t) :
    Resumed s t (sitePC base 35) ∧ Holding l j t ∧ t.regs.rax = l.nonce.base ∧
    Sent l (w.packet i) code (byteView s.mem) (byteView t.mem) ∧
    SendMessage.X86_64.Protected c (sendCall base s) es ∧ SendMessage.X86_64.RaceFree c (sendCall base s) t es := by
  have push := send_frame base g h
  have payload := input.call g ok push
  obtain ⟨out,post,safe,race⟩ := send_effect (g.packet ok) payload en run
  have back := send_return out
  exact ⟨back,back.holds h,out.value,
    post.prepend (g.packet ok) (call_stable g push) (call_text g push),safe,race⟩

end Discv5.RequestsResend.X86_64
