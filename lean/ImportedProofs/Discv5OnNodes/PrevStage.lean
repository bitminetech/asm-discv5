import ImportedProofs.Discv5OnNodes.StageMap
import ImportedProofs.Discv5OnNodes.Snapshot

namespace Discv5.OnNodes
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords recordAddress EncodedTail)
open SendMessage (Word Layout)
open OnPong (Query describe shape first field number origin location counts Decoded SameId Agrees Matches)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000


open Arm64 (Memory)
open LookupAdvance (Unchanged)

def PriorStage (l : Layout) (i : Input) (m n : Memory) (j : Nat) :=
  l.isa = .arm64 → ∀ k x, (visitLayout l i k x).Valid →
    ∀ p, (visitLayout l i k x).record.Contains p →
      n.read8 p = ((prefixItems i.query j).foldl (stageMap (visitLayout l i k x).record.base) m).read8 p

variable {l : Layout} {i : Input} {m n t : Memory} {j : Nat} {x : Item}

theorem PriorStage.begin (h : Unchanged l m n) : PriorStage l i m n (start i.query) := by
  intro _ k y valid p hit
  rw [prefix_begin,List.foldl_nil]
  exact h p (.inr (.inl ((NodesRecord.Layout.record_inside valid).2 p hit)))

theorem PriorStage.keep (prior : PriorStage l i m n j) (same : Unchanged l n t) :
    PriorStage l i m t j := by
  intro arm k y valid p hit
  exact (same p (.inr (.inl ((NodesRecord.Layout.record_inside valid).2 p hit)))).trans
    (prior arm k y valid p hit)

def StageStep (l : Layout) (i : Input) (j : Nat) (x : Item) (n t : Memory) :=
  l.isa = .arm64 → ∀ p, (visitLayout l i j x).record.Contains p →
    t.read8 p = (stageMap (visitLayout l i j x).record.base n x).read8 p

theorem PriorStage.next (prior : PriorStage l i m n j) (child : Child i.query j x)
    (step : StageStep l i j x n t) : PriorStage l i m t (j+subtreeRecords x) := by
  intro arm k y valid p hit
  rw [child.prefix,List.foldl_append,List.foldl_cons,List.foldl_nil]
  exact (step arm p hit).trans (stage_point _ _ (prior arm k y valid p hit))

end Discv5.OnNodes
