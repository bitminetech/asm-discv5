import Proofs.Discv5NodesRecordEffects
import Proofs.Discv5NodesRecordSnapshot
import Proofs.Discv5NodesRecordStack

namespace Discv5.NodesRecord
open Discv5.Baseline
open Discv5.OnAddNode (Reader Inside belowSP)
open Discv5.CandidateInsert (alreadyKnown)

variable {l : Layout} {idx : Nat} {m n : Reader} {r : ENRDecode.CheckedRecord}
  {d : Descriptor l} {dec : OnAddNode.Decompress} {ver : OnAddNode.Verify}

def DataByte (l : Layout) (a : Address) : Prop :=
  l.workspace.Contains a ∨ l.stateRegion.Contains a ∨ l.actions.Contains a

theorem DataByte.stack {a : Address} (hit : DataByte l a) (v : l.Valid) :
    ¬l.stack.Contains a :=
  hit.elim (v.workspaceStack a) (fun h => h.elim (v.stateStack a) (v.actionsStack a))

theorem DataByte.child {a : Address} (hit : DataByte l a) (v : l.Valid) :
    ¬l.childStack.Contains a :=
  fun h => hit.stack v ((Layout.stack_partition v).2.2.1.2 a h)

theorem DataByte.link {a : Address} (hit : DataByte l a) (v : l.Valid) :
    ¬l.link.Contains a :=
  fun h => hit.stack v ((Layout.stack_partition v).2.1.2 a h)

def DataSame (l : Layout) (m n : Reader) : Prop :=
  ∀ a, DataByte l a → m.byte a = n.byte a

theorem DataSame.trans {o : Reader} (h : DataSame l m n) (k : DataSame l n o) :
    DataSame l m o := fun a hit => (h a hit).trans (k a hit)

theorem DataSame.resident (h : DataSame l m n) (v : l.Valid)
    (ok : OnAddNode.selected dec ver d.wire = some r) (before : Resident d r n.byte) :
    Resident d r m.byte :=
  before.staged v (OnAddNode.valid_length ok).2 (accepted_key ok) (fun a hit _ => h a (.inl hit))

theorem DataSame.view (h : DataSame l m n) (v : l.Valid)
    (a : Address) (hit : l.view.Contains a) : m.byte a = n.byte a :=
  h a (.inl ((Layout.view_inside v).2 a hit))

theorem DataSame.peer (h : DataSame l m n) (v : l.Valid) (before : StagedPeer l n r) :
    StagedPeer l m r :=
  StagedPeer.preserve v before (h.view v)

def seenAt (l : Layout) (m : Reader) :=
  alreadyKnown (peerAt m l.view.base) (peers m l.lookup)

theorem DataSame.seen (h : DataSame l m n) (v : l.Valid) (slot : l.lookupIndex = some idx)
    (limit : peerCount n l.lookup ≤ 16) : seenAt l m = seenAt l n := by
  have whole := Layout.lookup_bounds v slot
  have candidates := (Layout.lookup_writes v slot).2.1
  have eq : m.Same n (l.lookup+48#64) 1800 :=
    same_region candidates.1 (fun a hit => h a (.inr (.inl (whole.1.2 a (candidates.2 a hit)))))
  have ids : m.Same n l.view.base 104 := same_region (Layout.view_inside v).1 (h.view v)
  unfold seenAt
  rw [peer_preserved ids,peers_preserved eq limit]

end Discv5.NodesRecord
