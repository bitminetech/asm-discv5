import ImportedProofs.Discv5HandleMessage.ScratchWords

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


open Crypto.Baseline (Address)
variable {code : Word → Prop} {n t : Memory} {d : SendMessage.Input}
  {dst src : Word} {len : Nat} {pl : Rlp.Baseline.Placement}

/-- The caller image and private spill area are both read-only to callees. -/
structure Shield (code : Word → Prop) (m n : Memory) : Prop where
  byte : ∀ q, code q → n.read8 q = m.read8 q

theorem Shield.trans (left : Shield code m n) (right : Shield code n t) : Shield code m t :=
  ⟨fun q h => (right.byte q h).trans (left.byte q h)⟩

theorem Shield.transfer (free : ∀ q, code q → ¬ l.scratch.Contains q)
    (ranges : Ranges l dst src len) (copied : RequestDispatch.Copied l code dst src len m n) :
    Shield code m n := by
  exact ⟨fun q hit => copied.stable q (.inl hit) (fun h => free q hit (ranges.output.2 q h))⟩

theorem Shield.items (v : l.Valid d) (free : ∀ q, code q → ¬ l.scratch.Contains q)
    (kept : ∀ q, code q → ¬(OnPong.itemsArea l).Contains q → n.read8 q = m.read8 q) :
    Shield code m n :=
  ⟨fun q hit => kept q hit (fun row => free q hit ((items_inside v).2 q row))⟩

end Discv5.HandleMessage
