import ImportedProofs.Discv5LookupStart.Under
import ImportedProofs.Discv5RequestEnd.Loans
import ImportedProofs.Discv5OnPong.Fill

namespace Discv5.OnPong
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords)
open SendMessage (Word Layout)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

open SendMessage (Within offset_within offsets_apart offset_nat workPrefix)
open SendMessage.Layout (atOffset)
open Crypto.Baseline (Address Region)
open PacketEncode (SameBytes)
open Arm64 (Memory)
open NodesSend (selectorAt)

variable {l : Layout} {i : Input} {d : SendMessage.Input} {m n t : Memory}
  {q : Word} {k j : Nat}

open Reference.MsgField (EncodedTail recordAddress)
open Copy.ARM64 (readBytes readBytes_length)

variable {a : Query} {x : Item}

open LookupAdvance (Unchanged lookupArea)
open RequestEnd (nodeAreaAt node_inside)

variable {code : Address → Prop}

def Below (l : Layout) (q : Address) := l.sp.toNat ≤ q.toNat ∧ q.toNat < (top l).toNat

theorem Below.frame (hit : Below l q) (g : Bounds l code) :
    (outer l).Contains q ∨ LookupStart.Below l q := by
  by_cases before : q.toNat < (LookupStart.top l).toNat
  · exact .inr ⟨hit.1,before⟩
  exact .inl ⟨Nat.le_of_not_gt before,(g.top_nat ▸ hit.2 : q.toNat < (outer l).base.toNat + (outer l).bytes)⟩

theorem Below.separate (hit : Below l q) (g : Bounds l code) (s : Space l d (reserve l code)) :
    ¬ (borrow l code q ∨ Reply.Data l q) := by
  rcases hit.frame g with here | lower
  · exact fun b => b.elim (fun z => g.child.separate q z here)
      (fun z => (s.text q (.inl (.inr here))).2 (.inr z))
  · exact fun b => lower.separate g.child s (b.imp_left Or.inl)

theorem Below.area (hit : Below l q) (g : Bounds l code) (s : Space l d (reserve l code)) :
    footprint l code q :=
  (hit.frame g).elim (fun a => .inl (.inl (.inr a))) (fun b => b.area g.child s)

theorem end_layout (l : Layout) (i : Input) (d : SendMessage.Input) (bound : j < 32) :
    RequestEnd.LayoutAt l (ending l i d j) d ⟨j,bound⟩ :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun bad => False.elim ((by decide : (2#8 : BitVec 8) ≠ 1) bad)⟩

theorem found_nonzero (v : l.Valid d) (ok : found i j = some k) : member l k ≠ 0 :=
  RequestEnd.node_nonzero (i := ending l i d j) v rfl ok

def foundAddress (l : Layout) (i : Input) (j : Nat) :=
  ((found i j).map (member l)).getD 0

def requestAddress (l : Layout) (i : Input) :=
  ((matched i).map fun j => (record l j).base).getD 0

theorem offset_record (l : Layout) (j : Nat) :
    l.state + BitVec.ofNat 64 RequestMatch.requestsOffset +
      BitVec.ofNat 64 (j * RequestMatch.slotSize) = (record l j).base := by
  change l.state + BitVec.ofNat 64 233136 + BitVec.ofNat 64 (j*152) =
    l.state + BitVec.ofNat 64 (233136+152*j)
  rw [Nat.mul_comm j,BitVec.ofNat_add,BitVec.add_assoc]

end Discv5.OnPong
