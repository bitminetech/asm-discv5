import ImportedProofs.Discv5SendMessage.Retain

namespace Discv5.SendMessage
open Crypto.Baseline (Address Region)
open PacketEncode (Bytes SameBytes)
open Arm64 (Memory)

variable {l : Layout} {i : Input} {code : Address → Prop} {m n : Memory} {count status : Word}

theorem read_retained (v : l.Valid i)
    (run : EncoderResult l i count (encoderLoan l code) m n status)
    {r : Region} (loan : Layout.ReadLoan l r) :
    SameBytes m n r := by
  apply encoder_keeps run loan.well.1
  · intro a h
    rcases loan.contained with st|sc
    · exact .inr (.inl (st.2 a h))
    · exact .inr (.inr (.inl (sc.2 a h)))
  · rintro a h (stack|header|output)
    · exact Layout.stack_read v loan a ⟨stack,h⟩
    · exact loan.header a ⟨header,h⟩
    · exact loan.output a ⟨output,h⟩

theorem queue_after (v : l.Valid i) (q : Queue m l i)
    (run : EncoderResult l i count (encoderLoan l code) m n status) :
    Queue n l i := by
  have same := queue_retained v run
  have ep := read_retained v run (Layout.endpoint_read v)
  have ptr : Layout.ReadLoan l (Layout.atOffset l.scratch 16 8) :=
    Layout.scratch_read v (by decide) (by decide) (by decide) (by decide) (by decide)
  have size : 24 ≤ l.actions.bytes := by rw [v.queue]; have := v.capacity; omega
  refine ⟨((read_retained v run ptr).first (by exact Nat.le_refl 8)).trans q.ptr,
    (same.first (by omega)).trans q.capacity,(same.word 16 size).trans q.used,?_⟩
  intro k
  have bytes : l.endpoint.bytes = 32 := by unfold Layout.endpoint; cases l.origin <;> rfl
  exact (ep.octet k.val (by rw [bytes]; exact k.isLt)).trans (q.endpoint k)

structure Dispatch (l : Layout) (i : Input) (m n : Memory) (status : Address) : Prop where
  nonce : Bytes n l.nonce.base (reference i).nonce.toList
  state : SameBytes m n l.stateArea
  queue : Queue n l i
  old : SameBytes m n l.actions
  branch : status = if (material i).message.size ≤ 1193 then 0 else 6
  ready : status = 0 → PacketReady n l i
  failed : status ≠ 0 → (reference i).send = none ∧ QueueResult m n l i

theorem after_encoder (v : l.Valid i) (q : Queue m l i) (data : ReadyBody m l i)
    (run : EncoderResult l i count (encoderLoan l code) m n status) :
    Dispatch l i m n status := by
  have stable := queue_retained v run
  refine ⟨returned_nonce data run,state_retained v run,queue_after v q run,stable,
    encode_status run,enqueue_input run,?_⟩
  intro failed
  have no := (no_enqueue run failed).2.1
  exact ⟨no,by unfold QueueResult; rw [no]; exact stable⟩

end Discv5.SendMessage
