import Proofs.Discv5NodesRecordRISCV64Peers

namespace Discv5.NodesRecord.RISCV64
open Discv5.Baseline
open Discv5.OnAddNode.RISCV64 (reader)
open LeanRV64D Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)

set_option maxRecDepth 12000
set_option maxHeartbeats 2400000

section Search
open Discv5.CandidateFind.RISCV64

theorem find_run (checked : Equal CandidateFind.RISCV64.requirements)
    {l : Layout} {idx : Nat} {p : Placement} {base : Address} {s : Machine}
    (v : l.Valid) (slot : l.lookupIndex = some idx)
    (row : lookup s = l.lookup) (query : needle s = l.view.base)
    (entry : CandidateFind.RISCV64.Entry p s base) :
    ∃ t events, Completed base s t events ∧ events.length ≤ bound ∧ ABIFrame s t ∧
      (∃ value, t.regs.get? .x10 = some value) ∧
      ((t.regs.get? .x10).getD 0 ≠ 0 ↔ CandidateInsert.alreadyKnown
        (peerAt (reader p s) l.view.base) (peers (reader p s) l.lookup) = true) ∧
      OutsideSpill p s t := by
  have term := checked.termination
  have ref := checked.reference
  have abi := checked.abi
  have effects := checked.effects
  simp only [CandidateFind.RISCV64.requirements] at term ref abi effects
  obtain ⟨t,events,done,steps⟩ := (term p s base entry).1
  have res := ref p s base t events entry done
  have kept := abi p s base t events entry done
  have eff := effects p s base t events entry done
  refine ⟨t,events,done,steps,kept,⟨_,res⟩,?_,eff.2⟩
  unfold Returned at res
  rw [res]
  simp only [Option.getD_some]
  rw [← row,← query]
  have hit := peer_present v slot (reader p s) (by rw [← row]; exact entry.countLimit)
  rw [← row,← query] at hit
  exact hit

end Search

section Insertion
open Discv5.CandidateInsert.RISCV64

theorem active_after (p : Placement) (s t : Machine) :
    active p s t = peers (reader p t) (lookup s) := by
  unfold active peers
  apply List.map_congr_left
  intro i _
  rw [readSlot,peer_read]
  rfl

theorem insert_run (checked : Equal CandidateInsert.RISCV64.requirements)
    {l : Layout} {p : Placement} {base : Address} {s : Machine}
    (self : localId p s = l.selfId.base) (row : lookup s = l.lookup)
    (peer : node s = l.view.base) (entry : CandidateInsert.RISCV64.Entry p s base) :
    ∃ t events, Completed base s t events ∧ events.length ≤ 26000 ∧
      peers (reader p t) l.lookup = (insertion (reader p s) l.selfId.base l.lookup l.view.base).2 ∧
      (t.regs.get? .PC = some (link s) ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧
        ∀ i < 13, savedGpr t i = savedGpr s i) ∧
      RAMFrame p.ordinary s t ∧ Kept s t ∧ OutsideWrites p s t := by
  have term := checked.termination
  have ref := checked.reference
  have abi := checked.abi
  have effects := checked.effects
  have safe := checked.memorySafety
  simp only [CandidateInsert.RISCV64.requirements] at term ref abi effects safe
  obtain ⟨t,events,done,steps,_⟩ := term p s base entry
  have res := (ref p s base t events entry done).2.1
  have kept := abi p s base t events entry done
  have eff := effects p s base t events entry done
  have frame := (safe p s base t events entry done).2
  rw [active_after,insertion_read,self,row,peer] at res
  exact ⟨t,events,done,steps,res,kept,frame.1,eff⟩

end Insertion
end Discv5.NodesRecord.RISCV64
