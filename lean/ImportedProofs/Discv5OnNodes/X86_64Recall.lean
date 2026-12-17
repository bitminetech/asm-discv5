import ImportedProofs.Discv5OnNodes.X86_64Args

noncomputable section
namespace Discv5.OnNodes.X86_64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu}
variable {n j : Nat} {q : Address}

open Bucket.X86_64 (read_write_word)

open OnAddNode.X86_64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : ENRDecode.X86_64.LinkLayout} {x : Item}


theorem Setup_words (o : Start l i d code initial)
    (setup : Setup l code (byteView s.mem) (byteView t.mem)) :
    (byteView t.mem).read64 (top l) = (byteView s.mem).read64 (top l) ∧
    (byteView t.mem).read64 (top l+8#64) = (byteView s.mem).read64 (top l+8#64) := by
  have same : SameBytes (byteView s.mem) (byteView t.mem) (own l) :=
    ⟨o.envelope.valid,fun q hit => setup q (.inl (.inr hit))⟩
  exact ⟨same.first (by rw [o.parent]; change 8 ≤ 80; decide),
    same.word 8 (by rw [o.parent]; change 8+8 ≤ 80; decide)⟩

end Discv5.OnNodes.X86_64
