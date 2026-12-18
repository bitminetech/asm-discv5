import ImportedProofs.Discv5HandleMessage.Agreement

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

open PacketEncode (SameBytes)
open RequestDispatch (Copied)
open Crypto.Baseline (Address)

variable {d : SendMessage.Input} {n t : Memory} {code : Address → Prop}

theorem body_agrees {offset : Nat} {plaintext : ByteArray} {tag : UInt8} (v : l.Valid d)
    (h : Incoming l m plaintext offset) (split : plaintext.data.toList = tag :: body.data.toList)
    (positive : 0 < body.size) (prior : SameBytes (stage l m body.size) n l.scratch)
    (step : Copied l code ((encodedArea l).base+24#64) (inputStart l offset+1#64) body.size n t) :
    SameBytes (copied l m body) t l.scratch := by
  have eq := transfer_agrees (body_ranges v h split positive) prior step
  rw [staged_source h split] at eq
  exact eq

theorem prepared_of_stores (v : l.Valid d) (small : body.size ≤ 1279)
    (same : SameBytes (staged l m body) t l.scratch) :
    Prepared l m body t.read8 := by
  have src := encoded_inside v
  have dst := items_inside v
  constructor
  · intro k hk
    exact same.byte _ (src.2 _ (Crypto.ARM64.Imported.caller_region_contains_offset _
      src.1 k (by change k < 1304; omega)))
  · intro k hk
    exact same.byte _ (dst.2 _ (Crypto.ARM64.Imported.caller_region_contains_offset _
      dst.1 k (by change k < 40984; omega)))

theorem id_agrees {id : ByteArray} {q : Word} (v : l.Valid d)
    (h : Identifier l m q body id) (bound : body.size ≤ 1279) (small : id.size ≤ 8)
    (prior : SameBytes (clear l m id.size) n l.scratch)
    (step : Copied l code (l.scratch.base+64) (OnPong.addr l m q) id.size n t) :
    SameBytes (store l m id) t l.scratch := by
  have eq := transfer_agrees (id_ranges v h bound small) prior step
  rw [store_copy h bound] at eq
  exact eq

end Discv5.HandleMessage
