import ImportedProofs.Discv5RequestDispatch.Chain
import ImportedProofs.Discv5OnNodes.Flow

namespace Discv5.OnNodes
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords recordAddress EncodedTail)
open SendMessage (Word Layout)
open OnPong (Query describe shape first field number origin location counts Decoded SameId Agrees Matches)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000


variable {S E : Type} {x y : OnNodes.Op → S → E → S → Prop}
  {xs : List OnNodes.Op} {s t u v : S} {es fs : List E} {check : E → E → Prop}

inductive Aligned (check : E → E → Prop) : List E → List E → Prop where
  | nil : Aligned check [] []
  | cons {e f es fs} (head : check e f) (tail : Aligned check es fs) :
      Aligned check (e::es) (f::fs)

theorem compare_steps (left : Chain x xs s es t) (right : Chain y xs u fs v)
    (one : ∀ op s e t u f v, x op s e t → y op u f v → check e f) :
    Aligned check es fs := by
  induction left generalizing u fs v with
  | nil => cases right; exact .nil
  | cons first _ ih =>
    cases right with
    | cons second rest => exact .cons (one _ _ _ _ _ _ _ first second) (ih rest)

end Discv5.OnNodes
