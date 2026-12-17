import ImportedProofs.Discv5RequestDispatch.Commit
import ImportedProofs.Discv5RequestsResend.Fields

namespace Discv5.RequestsResend
open RequestDispatch
open SendMessage (Layout Word Input)
open Arm64 (Memory)
open PacketEncode (SameBytes Bytes)

set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

open NodesPack (after)

variable {l : Layout} {i : Input} {code : Word → Prop} {m n r s t u : Memory}
  {j k : Fin 32} {w : Wire}

structure Updated (l : Layout) (code : Word → Prop) (j : Fin 32) (i : Input)
    (m t : Memory) : Prop where
  progress : Space l (after i) code
  next : Core t l (after i)
  challenge : ∀ k < 12, t.read8 ((record l j.val).base+112+BitVec.ofNat 64 k) = nonceAt i k
  deadline : t.read64 ((record l j.val).base+128) = i.now+1000
  same : ∀ k, k < 152 → (k < 112 ∨ 124 ≤ k ∧ k < 128 ∨ 136 ≤ k) →
    t.read8 (cell l j k) = m.read8 (cell l j k)
  other : ∀ k : Fin 32, k ≠ j → SameBytes m t (record l k.val)
  epoch : SameBytes m t (sequence l)
  counter : SameBytes m t (requestCounter l)
  text : ∀ q, Reply.loan l code q → t.read8 q = m.read8 q
  trace : ∃ n r, Deposited (selectSlot l j) i j code m n r ∧ Patch l code r t j 128 8 (i.now+1000)

theorem update (g : Space l i code) (h : Deposited (selectSlot l j) i j code m n r)
    (d : Patch l code r t j 128 8 (i.now+1000)) :
    Updated l code j i m t := by
  obtain ⟨change,stored,fixed⟩ := deadline_change d g
  have valid : l.Valid (after i) := {h.sent.valid with}
  have step : Space l (after i) code := {g with valid := valid}
  have frame := change.protected g (inside_table g.valid j.isLt)
  have root := g.selected j
  refine ⟨step,frame.core valid (Core.erase h.next),?_,stored,?_,
    fun k ne => (h.other root ne).trans (change.other g ne),
    (h.epoch root).trans (change.epoch g),(h.counter root).trans (change.counter g),
    fun q hit => (change.text g (record_inside g.valid j.isLt) q hit).trans (h.text q hit),⟨n,r,h,d⟩⟩
  · intro k hk
    have eq := fixed (112+k) (by omega) (by omega)
    rw [cell,BitVec.ofNat_add,← BitVec.add_assoc] at eq
    exact eq.trans (h.value k hk)
  · intro k hk miss
    exact (fixed k hk (by omega)).trans (h.keep root hk (by omega))

theorem Updated.prepend (h : Updated l code j i n t) (g : Space l i code)
    (push : Reply.CallFrame l code m n) : Updated l code j i m t := by
  have frame := call_stable g push
  have text := call_text g push
  have slot := frame.state.inside (record_inside g.valid j.isLt)
  obtain ⟨w,r,send,write⟩ := h.trace
  refine ⟨h.progress,h.next,h.challenge,h.deadline,
    fun k hk miss => (h.same k hk miss).trans (slot.octet k hk),?_,
    (frame.state.inside (seq_inside g.valid)).trans h.epoch,
    (frame.state.inside (counter_inside g.valid)).trans h.counter,
    fun q hit => (h.text q hit).trans (text q hit),w,r,
    send.prepend (g.selected j) ⟨frame.state,frame.work,frame.actions⟩ text,write⟩
  exact fun k ne => (frame.state.inside (record_inside g.valid k.isLt)).trans (h.other k ne)

end Discv5.RequestsResend
