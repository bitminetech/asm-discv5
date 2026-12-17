import ImportedProofs.Discv5RequestsResend.RISCV64Cross
noncomputable section

namespace Discv5.RequestsResend.RISCV64
open RequestDispatch
open RequestDispatch.RISCV64
open SendMessage (Layout Input Word)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

set_option maxRecDepth 28000
set_option maxHeartbeats 2200000

variable {s t : Machine} {l : Layout} {i : Input} {q : Word}
variable {p : Placement} {base : Address}
variable {code : Address → Prop} {j : Fin 32} {w : Wire}

theorem format_entry (g : Space l i code) (h : Holding l j s) (src : Buffer l i j w (ramView p s))
    (mapping : RequestMessage.RISCV64.DispatchMapping p (messageCall s base l.scratch.base (record l j.val).base) (childPC base .message) code) :
    RequestMessage.RISCV64.Entry p (messageCall s base l.scratch.base (record l j.val).base) (childPC base .message) ∧ Buffer l i j w (ramView p (messageCall s base l.scratch.base (record l j.val).base)) := by
  have b := src.stable g.valid (call_stable g (message_frame p base g h))
  exact ⟨message_entry (message_args p base h b) g mapping,b⟩

theorem format_return {xs} (g : Space l i code) (h : Holding l j s)
    (src : Buffer l i j w (ramView p s)) (en : RequestMessage.RISCV64.Entry p (messageCall s base l.scratch.base (record l j.val).base) (childPC base .message))
    (run : RequestMessage.RISCV64.Completed (childPC base .message) (messageCall s base l.scratch.base (record l j.val).base) t xs)
    (unique : ∀ a b, Reply.footprint l code a → Reply.footprint l code b → p.physical a = p.physical b → a = b) :
    Resumed s t (sitePC base 38) ∧ Holding l j t ∧
    Payload l (w.packet i) (ramView p t) ∧ Reply.Stable l (ramView p s) (ramView p t) ∧
    (∀ q, Reply.loan l code q → (ramView p t).read8 q = (ramView p s).read8 q) := by
  have push := message_frame p base g h
  have frame := call_stable g push
  have b := src.stable g.valid frame
  have args := message_args p base h b
  obtain ⟨same,data,size,offset⟩ := message_ready args g en run b.before b.value b.valid unique
  have back := message_return en run
  have keep := same.stable g
  exact ⟨back,back.holds h,⟨data,size,offset⟩,
    ⟨frame.state.trans keep.state,frame.work.trans keep.work,frame.actions.trans keep.actions⟩,
    fun q hit => (same.loan g hit).trans (call_text g push q hit)⟩

variable {c : SendMessage.RISCV64.Context p l (w.packet i) (Reply.loan l code)}

theorem transport_entry (g : Space l i code) (h : Holding l j s)
    (origin : l.origin = .request j) (ok : w.Valid) (input : Payload l (w.packet i) (ramView p s))
    (dest : c.base = childPC base .send) (stop : c.stop = (sitePC base 42))
    (mapping : SendMessage.RISCV64.ReplyHost (g.packet ok).valid c (sendCall s base l.scratch.base (record l j.val).base)) :
    SendMessage.RISCV64.Interface c (sendCall s base l.scratch.base (record l j.val).base) ∧ Payload l (w.packet i) (ramView p (sendCall s base l.scratch.base (record l j.val).base)) := by
  have push := send_frame p base g h
  have payload := input.call g ok push
  exact ⟨establish (g.packet ok) h.arch dest stop (send_args base h origin)
    payload.data payload.size payload.offset mapping,payload⟩

theorem transport_return {es} (g : Space l i code) (h : Holding l j s)
    (ok : w.Valid) (input : Payload l (w.packet i) (ramView p s))
    (en : SendMessage.RISCV64.Interface c (sendCall s base l.scratch.base (record l j.val).base)) (run : SendMessage.RISCV64.Execution c (sendCall s base l.scratch.base (record l j.val).base) es t) :
    Resumed s t (sitePC base 42) ∧ Holding l j t ∧ t.regs.get? .x10 = some l.nonce.base ∧
    Sent l (w.packet i) code (ramView p s) (ramView p t) ∧
    SendMessage.RISCV64.Protected c (sendCall s base l.scratch.base (record l j.val).base) es ∧ SendMessage.RISCV64.RaceFree c (sendCall s base l.scratch.base (record l j.val).base) t es := by
  have push := send_frame p base g h
  have payload := input.call g ok push
  obtain ⟨out,post,safe,race⟩ := send_effect (g.packet ok) payload en run
  have back := send_return out
  exact ⟨back,back.holds h,out.value,
    post.prepend (g.packet ok) (call_stable g push) (call_text g push),safe,race⟩

end Discv5.RequestsResend.RISCV64
