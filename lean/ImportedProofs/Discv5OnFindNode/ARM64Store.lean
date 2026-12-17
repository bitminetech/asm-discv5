import ImportedProofs.Discv5OnFindNode.ARM64Follow
namespace Discv5.OnFindNode.ARM64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {n j : Nat} {q : Address}

open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords)
open NodesSend (selectorAt)

variable {ds : List Nat} {ys : List Selector} {v : Word} {z : Item} {dist : Nat}

variable {c : Driver l i d code initial}

theorem writable_text (o : Start l i d code initial)
    (area : SendMessage.Within (Crypto.Baseline.Region.mk q 8) (temporary l)) :
    ∀ z < 8, ¬ (callerCode initial).Contains (q + BitVec.ofNat 64 z) := by
  intro z hz hit
  have cell := area.2 _ (in_word area.1 hz)
  exact (o.envelope.text (o.image _ hit)).2.2 (.inr (.inl ((temporary_in o.before.valid).2 _ cell)))

end Discv5.OnFindNode.ARM64
