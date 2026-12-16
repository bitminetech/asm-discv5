import ImportedProofs.Discv5SendMessage.Loans

namespace Discv5.SendMessage
open Crypto.Baseline (Address Region BorrowScope)
open PacketEncode (packetScope SameBytes Workspace)
open Arm64 (Memory)

variable {l : Layout} {i : Input} {code : Address → Prop} {m n : Memory} {count status : Word}

/-- Private storage remains under the parent call's exclusive loan. The
    encoder borrows the portion outside its own writable footprint as
    read-only, including the parent's saved registers and the queue. -/
def privateArea (l : Layout) (a : Address) : Prop :=
  l.stack.Contains a ∨ l.stateArea.Contains a ∨ l.scratch.Contains a ∨ l.actions.Contains a

def scope (l : Layout) (code : Address → Prop) : BorrowScope where
  shared := code
  exclusive := privateArea l

def encoderWrites (l : Layout) (a : Address) : Prop :=
  l.frame.stack.Contains a ∨ l.header.Contains a ∨ l.output.Contains a

def encoderLoan (l : Layout) (code : Address → Prop) (a : Address) : Prop :=
  code a ∨ (privateArea l a ∧ ¬encoderWrites l a)

theorem loan_workspace (v : l.Valid i) (text : Layout.TextSeparate l code) (count : Word) :
    Workspace (l.encoder (selected i) count) l.frame (packet i (material i)) (encoderLoan l code) := by
  have w := Layout.encoder_workspace v count text
  refine ⟨w.valid,w.stack,w.header,w.packet,?_⟩
  intro a write read
  apply w.separate a write
  rcases read with (c|held)|input
  · exact .inl c
  · exact (held.2 write).elim
  · exact .inr input

theorem encoder_delegation (v : l.Valid i) (code : Address → Prop) (count : Word) :
    PacketEncode.Delegation (scope l code)
      (packetScope (l.encoder (selected i) count) l.frame (encoderLoan l code)) := by
  have writes : ∀ a, encoderWrites l a → privateArea l a := by
    rintro a (st|hdr|out)
    · exact .inl ((Layout.frame_stack v).2 a st)
    · exact .inr (.inr (.inl ((Layout.header_region v).2.2 a hdr)))
    · exact .inr (.inr (.inl ((Layout.output_region v).2.1.2 a out)))
  have loan {r : Region} (read : Layout.ReadLoan l r) {a : Address} (h : r.Contains a) :
      privateArea l a := by
    rcases read.contained with state|scratch
    · exact .inr (.inl (state.2 a h))
    · exact .inr (.inr (.inl (scratch.2 a h)))
  refine ⟨?_,writes⟩
  intro a held
  rcases held with shared|exclusive
  · rcases shared with (c|held)|dst|key|msg
    · exact .inl c
    · exact .inr held.1
    · exact .inr (loan (Layout.destination_read v count) dst)
    · exact .inr (loan (Layout.key_read v count) key)
    · exact .inr (loan (Layout.message_read v (selected i) count) msg)
  · exact .inr (writes a exclusive)

theorem encoder_keeps (run : EncoderResult l i count (encoderLoan l code) m n status)
    {r : Region} (valid : r.Valid) (inside : ∀ a, r.Contains a → privateArea l a)
    (away : ∀ a, r.Contains a → ¬encoderWrites l a) : SameBytes m n r :=
  ⟨valid,fun a h => run.shared a (.inl (.inr ⟨inside a h,away a h⟩))⟩

theorem state_retained (v : l.Valid i)
    (run : EncoderResult l i count (encoderLoan l code) m n status) :
    SameBytes m n l.stateArea := by
  apply encoder_keeps run v.state.1 (fun _ h => .inr (.inl h))
  rintro a state (stack|header|output)
  · exact v.stackState a ⟨(Layout.frame_stack v).2 a stack,state⟩
  · exact v.stateScratch a ⟨state,(Layout.header_region v).2.2 a header⟩
  · exact v.stateScratch a ⟨state,(Layout.output_region v).2.1.2 a output⟩

theorem queue_retained (v : l.Valid i)
    (run : EncoderResult l i count (encoderLoan l code) m n status) :
    SameBytes m n l.actions := by
  apply encoder_keeps run v.actions.1 (fun _ h => .inr (.inr (.inr h)))
  rintro a queue (stack|header|output)
  · exact v.stackActions a ⟨(Layout.frame_stack v).2 a stack,queue⟩
  · exact v.scratchActions a ⟨(Layout.header_region v).2.2 a header,queue⟩
  · exact v.scratchActions a ⟨(Layout.output_region v).2.1.2 a output,queue⟩

end Discv5.SendMessage
