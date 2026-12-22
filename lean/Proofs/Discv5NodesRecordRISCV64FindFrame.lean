import Equal.Discv5CandidateFindRISCV64
import Proofs.Discv5NodesRecordBorrow
import Proofs.Discv5NodesRecordRISCV64Table
import Proofs.Discv5NodesRecordRISCV64Return

namespace Discv5.NodesRecord.RISCV64
open Discv5.Baseline
open Discv5.OnAddNode.RISCV64 (reader)
open LeanRV64D Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.NodeAdd.RISCV64 (Kept)

set_option maxRecDepth 12000
set_option maxHeartbeats 2400000

variable {l : Layout} {p : Placement} {base : Address} {s u t : Machine}

theorem find_spill (v : l.Valid) (target : l.target = .riscv64)
    (sp : u.regs.get? .x2 = some l.childSP) :
    OnAddNode.Inside (CandidateFind.RISCV64.stack u) l.childStack := by
  simp only [CandidateFind.RISCV64.stack,CandidateFind.RISCV64.stackPointer,sp,Option.getD_some]
  exact Layout.child_loan (n := 112) v (by rw [target]; decide)

theorem find_kept (h : CandidateFind.RISCV64.Kept u t) : Kept u t := by
  refine ⟨fun reg fixed => h.registers reg ?_,h.tags,h.effects,h.cycles,h.nondeterminism⟩
  cases reg <;> first | rfl | contradiction

theorem find_frame {code : Address} (v : l.Valid) (target : l.target = .riscv64)
    (sp : u.regs.get? .x2 = some l.childSP) (keep : Retained l p base s u)
    (disjoint : ∀ a b, DataByte l a → l.childStack.Contains b → p.physical a ≠ p.physical b)
    (entry : CandidateFind.RISCV64.Entry p u code)
    {trace} (complete : CandidateFind.RISCV64.Completed code u t trace)
    (abi : CandidateFind.RISCV64.ABIFrame u t)
    (outside : CandidateFind.RISCV64.OutsideSpill p u t) :
    Retained l p base s t ∧ DataSame l (reader p t) (reader p u) ∧ Live p u t := by
  have inside := (find_spill v target sp).2
  refine ⟨⟨fun a out => (outside a ?_).trans (keep.cells a out)⟩,?_,find_kept abi.2.2.2,?_⟩
  · rintro ⟨b,hit,eq⟩
    exact (out b eq).decoder (inside b hit)
  · intro a hit
    apply congrArg (fun o : Option (BitVec 8) => o.getD 0) (outside (p.physical a) _)
    rintro ⟨b,stack,eq⟩
    exact disjoint a b hit (inside b stack) eq
  · obtain ⟨w,run,frame,returned,_⟩ := CandidateFind.RISCV64.run_call
      _root_.RISCV64.discv5_equal.equal entry
    obtain ⟨_,eq⟩ := (CandidateFind.RISCV64.Replay.match_prefix entry run returned complete.1).2 complete.2
    cases eq
    refine ⟨?_,frame.stable.2.present⟩
    intro a missing
    apply outside
    rintro ⟨b,hit,rfl⟩
    exact missing (entry.platform.normal b hit)

end Discv5.NodesRecord.RISCV64
