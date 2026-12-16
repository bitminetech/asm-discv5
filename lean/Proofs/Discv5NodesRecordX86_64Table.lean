import Proofs.Discv5NodesRecordX86_64Peers

namespace Discv5.NodesRecord.X86_64
open Discv5.Baseline
open Discv5.OnAddNode.X86_64 (reader)
open X86

set_option maxRecDepth 12000
set_option maxHeartbeats 2400000

section Search
open Discv5.CandidateFind.X86_64

theorem find_run (checked : Equal CandidateFind.X86_64.requirements)
    {l : Layout} {idx : Nat} {auth : CandidateFind.X86_64.Authority} {s : Cpu}
    (v : l.Valid) (slot : l.lookupIndex = some idx)
    (row : lookup s = l.lookup) (query : needle s = l.view.base)
    (entry : CandidateFind.X86_64.Entry auth s) :
    ∃ t events, Completed s t events ∧ events.length ≤ bound ∧ ABIFrame s t ∧
      (t.regs.rax ≠ 0 ↔ CandidateInsert.alreadyKnown
        (peerAt (reader s) l.view.base) (peers (reader s) l.lookup) = true) ∧
      Frame s t.mem ∧ ambient t = ambient s := by
  have term := checked.termination
  have ref := checked.reference
  have abi := checked.abi
  have effects := checked.effects
  have safe := checked.memorySafety
  simp only [CandidateFind.X86_64.requirements] at term ref abi effects safe
  obtain ⟨t,events,done,steps⟩ := (term auth s entry).1
  have res := ref auth s t events entry done
  have kept := abi auth s t events entry done
  have eff := effects auth s t events entry done
  have frame := (safe auth s t events entry done).2
  refine ⟨t,events,done,steps,kept,?_,frame,eff.2⟩
  unfold Returned at res
  rw [res]
  rw [← row,← query]
  have hit := peer_present v slot (reader s) (by rw [← row]; exact entry.countLimit)
  rw [← row,← query] at hit
  exact hit

end Search

section Insertion
open Discv5.CandidateInsert.X86_64

theorem active_after (s t : Cpu) :
    active s t = peers (reader t) (lookup s) := by
  unfold active peers
  apply List.map_congr_left
  intro i _
  rw [readSlot,peer_read]
  rfl

theorem insert_run (checked : Equal CandidateInsert.X86_64.requirements)
    {l : Layout} {auth : CandidateFind.X86_64.Authority} {s : Cpu}
    (self : localId s = l.selfId.base) (row : lookup s = l.lookup)
    (peer : node s = l.view.base) (entry : CandidateInsert.X86_64.Entry auth s) :
    ∃ t events, Completed s t events ∧ events.length ≤ 10000 ∧
      peers (reader t) l.lookup = (insertion (reader s) l.selfId.base l.lookup l.view.base).2 ∧
      CandidateFind.X86_64.ABIFrame s t ∧ OutsideWrites s t ∧
      CandidateFind.X86_64.ambient t = CandidateFind.X86_64.ambient s := by
  have term := checked.termination
  have ref := checked.reference
  have abi := checked.abi
  have effects := checked.effects
  simp only [CandidateInsert.X86_64.requirements] at term ref abi effects
  obtain ⟨t,events,done,steps,_⟩ := (term auth s entry).1
  have res := (ref auth s t events entry done).2.1
  have kept := abi auth s t events entry done
  have eff := effects auth s t events entry done
  rw [active_after,insertion_read,self,row,peer] at res
  exact ⟨t,events,done,steps,res,kept,eff⟩

end Insertion
end Discv5.NodesRecord.X86_64
