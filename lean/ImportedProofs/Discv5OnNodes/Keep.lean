import ImportedProofs.Discv5OnNodes.Domain

namespace Discv5.OnNodes
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords recordAddress EncodedTail)
open SendMessage (Word Layout)
open OnPong (Query describe shape first field number origin location counts Decoded SameId Agrees Matches)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

open SendMessage (Within offset_within workPrefix)
open PacketEncode (SameBytes)
open Arm64 (Memory)
open Copy.ARM64 (readBytes_length)
open LookupAdvance (Unchanged)
open OnPong (input_id unchanged_scratch readId table_in descriptor_in widths_kept)

variable {l : Layout} {i : Input} {d : SendMessage.Input} {m n : Memory}

theorem Supplied.keep (h : Supplied l i d m) (same : Unchanged l m n) : Supplied l i d n := by
  have v := h.valid
  have stable := unchanged_scratch same v
  have room := v.room
  have pre : Within (workPrefix l) l.scratch := offset_within v.scratch.1 (by omega) (by decide)
  have protectedData : Protected l m n :=
    ⟨stable.inside pre,⟨v.actions.1,fun q b => same q (.inr (.inr b))⟩,
      fun q b _ _ => same q (.inl b)⟩
  have arg (off : Nat) (fit : off+32 ≤ l.scratch.bytes) :=
    stable.inside (offset_within v.scratch.1 fit (by decide : 0 < 32))
  have bytes := stable.inside (offset_within v.scratch.1 (off := 64) (n := 8) (by omega) (by decide))
  refine ⟨v,protectedData.core v h.data,h.decoded.keep v stable,h.routing.keep v (same.state v),
    (congrArg BitVec.toNat (stable.word 72 (by omega))).trans h.size,h.bounded,?_,
    input_id (arg 176 (by omega)) h.sender,input_id (arg 32 (by omega)) h.source,h.clock,?_⟩
  · intro full
    apply Eq.trans _ (h.id full)
    unfold readId
    apply congrArg (List.map UInt8.ofBitVec)
    apply List.ext_getElem
    · rw [readBytes_length,readBytes_length]
    intro j hj _
    rw [readBytes_length] at hj
    rw [Reply.read_index _ _ _ _ hj,Reply.read_index _ _ _ _ hj]
    exact bytes.octet j hj
  · intro xs hit
    apply widths_kept _ _ _ _ (h.widths xs hit)
    · intro j hj
      have records := (stable.inside (table_in v)).inside (h.decoded.inside v)
      have fit := stop_bound hit
      rw [stop_eq hit,children_sum] at fit
      exact (records.inside (descriptor_in j (Nat.lt_of_lt_of_le hj fit) records.valid)).word 24 (by simp)
    · intro w hw
      obtain ⟨item,_,rfl⟩ := List.mem_map.mp hw
      exact subtree_pos item

end Discv5.OnNodes
