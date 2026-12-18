import ImportedProofs.Discv5HandleMessage.Shield

namespace Discv5.HandleMessage
open Rlp.Reference Rlp.Layout
open EthLib.Serialization.Rlp (Item decode)
open Reference.MsgField (subtreeRecords childrenRecords EncodedTail recordAddress)
open SendMessage (Layout Word)
open Arm64 (Memory)
open Copy.ARM64 (readBytes readBytes_length)
open MsgFinish (nativeBytes)

set_option maxHeartbeats 1300000
set_option maxRecDepth 24000

variable {l : Layout} {m : Memory} {rs : Array Record} {body : ByteArray} {j : Nat}
  {x : Item} {xs : List Item}


open SendMessage (Within offset_within)
variable {n : Memory} {d : SendMessage.Input} {offset : Nat} {plaintext : ByteArray}

def Borrowed (l : Layout) (q : Word) :=
  ProtectedByte l q ∨ l.scratch.Contains q

theorem after_save (v : l.Valid d) (input : Incoming l m plaintext offset)
    (same : Shield (Borrowed l) m n) :
    Incoming l n plaintext offset ∧ Retained l m n := by
  have plain : Within l.plaintext l.scratch :=
    offset_within v.scratch.1 (by have := v.room; omega) (by decide)
  refine ⟨⟨?_⟩,retained_of_bytes v (fun q h => same.byte q (.inl h))⟩
  have byte (k : Nat) (hk : k < 1304) :=
    same.byte _ (.inr (plain.2 _ (Crypto.ARM64.Imported.caller_region_contains_offset _
      plain.1 k hk)))
  have fit := input.bounds
  obtain ⟨⟨⟨a,b,c,size⟩,lo,al,room,off,len⟩,data⟩ := input.list
  refine ⟨⟨⟨a,b,c,keep_word size ?_⟩,lo,al,room,keep_word off ?_,keep_word len ?_⟩,?_⟩
  · exact fun k hk => byte _ (by omega)
  · exact fun k hk => byte _ (by omega)
  · exact fun k hk => byte _ (by omega)
  · exact fun i => (byte (offset+i.val) (by omega)).trans (data i)

end Discv5.HandleMessage
