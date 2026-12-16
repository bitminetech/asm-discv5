import Proofs.Discv5NodesRecordARM64Peers

namespace Discv5.NodesRecord.ARM64
open Discv5.Baseline
open Discv5.OnAddNode.ARM64 (reader)
open Arm64

set_option maxRecDepth 12000
set_option maxHeartbeats 2400000

section Search
open Discv5.CandidateFind.ARM64

theorem find_run (checked : Equal CandidateFind.ARM64.requirements)
    {l : Layout} {idx : Nat} {s : State}
    (v : l.Valid) (slot : l.lookupIndex = some idx)
    (row : lookup s = l.lookup) (query : needle s = l.view.base)
    (entry : CandidateFind.ARM64.Entry s) :
    ∃ t events, Completed s t events ∧ events.length ≤ bound ∧ ABIFrame s t ∧
      (t.readReg64 .x0 ≠ 0 ↔ CandidateInsert.alreadyKnown
        (peerAt (reader s) l.view.base) (peers (reader s) l.lookup) = true) ∧
      OutsideStack s t ∧ (∀ a, t.mem.perm a = s.mem.perm a) ∧
      t.oracleIdx = s.oracleIdx ∧ t.trace = s.trace := by
  have term := checked.termination
  have ref := checked.reference
  have abi := checked.abi
  have effects := checked.effects
  have safe := checked.memorySafety
  simp only [CandidateFind.ARM64.requirements] at term ref abi effects safe
  obtain ⟨t,events,done,steps⟩ := (term s entry).1
  have res := ref s t events entry done
  have kept := abi s t events entry done
  have eff := effects s t events entry done
  have frame := (safe s t events entry done).2
  refine ⟨t,events,done,steps,kept,?_,frame.1,frame.2,eff.2⟩
  unfold Returned at res
  rw [res]
  rw [← row,← query]
  have hit := peer_present v slot (reader s) (by rw [← row]; exact entry.countLimit)
  rw [← row,← query] at hit
  exact hit

end Search

section Insertion
open Discv5.CandidateInsert.ARM64

theorem active_after (s t : State) :
    active (s.setMem t.mem) = peers (reader t) (lookup s) := by
  unfold active peers
  apply List.map_congr_left
  intro i _
  unfold readSlot
  change CandidateInsert.Candidate.mk (readNode t.mem _) _ = _
  rw [peer_read]
  rfl

theorem insert_run (checked : Equal CandidateInsert.ARM64.requirements)
    {l : Layout} {s : State}
    (self : localId s = l.selfId.base) (row : lookup s = l.lookup)
    (peer : node s = l.view.base) (entry : CandidateInsert.ARM64.Entry s) :
    ∃ t events, Completed s t events ∧ events.length ≤ retirementBudget ∧
      peers (reader t) l.lookup = (insertion (reader s) l.selfId.base l.lookup l.view.base).2 ∧
      Preserved s t ∧ OutsideWrites s t ∧ t.mem.perm = s.mem.perm ∧
      t.trace = s.trace ∧ t.oracleIdx = s.oracleIdx := by
  have term := checked.termination
  have ref := checked.reference
  have abi := checked.abi
  have effects := checked.effects
  have safe := checked.memorySafety
  simp only [CandidateInsert.ARM64.requirements] at term ref abi effects safe
  obtain ⟨t,events,done,steps,_⟩ := term s entry
  have res := (ref s t events entry done).2.1
  have kept := abi s t events entry done
  have eff := effects s t events entry done
  have frame := (safe s t events entry done).2
  rw [active_after,insertion_read,self,row,peer] at res
  exact ⟨t,events,done,steps,res,kept,frame.1,frame.2,eff.2.1,eff.2.2.1⟩

end Insertion
end Discv5.NodesRecord.ARM64
