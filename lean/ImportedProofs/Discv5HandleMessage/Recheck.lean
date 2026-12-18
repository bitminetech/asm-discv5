import ImportedProofs.Discv5HandleMessage.BufferPath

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

variable {n : Memory} {tag : UInt8} {outcome : Decision} {d : SendMessage.Input}

theorem FieldPath.decision (path : FieldPath l m body tag xs outcome) :
    outcome = classify tag (.list xs) := by
  cases path with
  | missing => rfl
  | nested => rfl
  | oversized id rest _ data limit =>
    rw [data.length] at limit
    change Decision.oversized = (if id.size ≤ 8 then _ else _)
    rw [if_neg (by omega)]
  | copy id rest _ data limit =>
    rw [data.length] at limit
    change Decision.identified id rest (handler tag) = (if id.size ≤ 8 then _ else _)
    rw [if_pos limit]

theorem FieldPath.at_return (path : FieldPath l m body tag xs outcome)
    (v : l.Valid d) (result : Table l n rs body) (root : itemAt rs body 0 = .list xs) :
    FieldPath l n body tag xs outcome := by
  rw [path.decision]
  exact result.field_path v root

theorem Table.first_address (h : Table l m rs body) (v : l.Valid d)
    (root : itemAt rs body 0 = .list xs) (present : firstField l xs ≠ 0#64) :
    firstField l xs = row l 1 ∧ 1 < rs.size := by
  cases xs with
  | nil => exact False.elim (present rfl)
  | cons x rest => exact ⟨(h.first v root).2.1,(h.first v root).2.2.1⟩

end Discv5.HandleMessage
