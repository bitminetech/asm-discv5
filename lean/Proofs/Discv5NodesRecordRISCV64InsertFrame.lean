import Proofs.Discv5NodesRecordRISCV64CountFrame
import Proofs.Discv5NodesRecordRISCV64Table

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

theorem insert_spill (v : l.Valid) (target : l.target = .riscv64)
    (sp : u.regs.get? .x2 = some l.childSP) (row : CandidateInsert.RISCV64.lookup u = l.lookup)
    (a : Address) (hit : CandidateInsert.RISCV64.Writable u a) :
    l.childStack.Contains a ∨ l.candidates.Contains a := by
  rcases hit with h | h | h
  · left
    simp only [CandidateInsert.RISCV64.callerStack,CandidateInsert.RISCV64.stackPointer,sp,Option.getD_some] at h
    exact (Layout.child_loan v (n := 112) (by rw [target]; decide)).2 a h
  · left
    simp only [CandidateInsert.RISCV64.childStack,CandidateInsert.RISCV64.stackPointer,sp,Option.getD_some,Region.Contains] at h
    apply (Layout.child_loan v (n := 224) (by rw [target]; decide)).2
    change (l.childSP-224#64).toNat ≤ a.toNat ∧ a.toNat < (l.childSP-224#64).toNat + 224
    omega
  · rw [CandidateInsert.RISCV64.tableLoan,CandidateInsert.RISCV64.countAddress,row] at h
    exact .inr h

theorem insert_kept (h : CandidateInsert.RISCV64.Kept u t) : Kept u t := by
  refine ⟨fun reg fixed => h.registers reg ?_,h.tags,h.effects,h.cycles,h.choices⟩
  cases reg <;> first | rfl | contradiction

theorem insert_frame {idx : Nat} (v : l.Valid) (target : l.target = .riscv64)
    (slot : l.lookupIndex = some idx) (keep : Retained l p base s u)
    (sp : u.regs.get? .x2 = some l.childSP) (row : CandidateInsert.RISCV64.lookup u = l.lookup)
    (frame : CandidateInsert.RISCV64.OutsideWrites p u t)
    (stack : ∀ a b, DataByte l a → l.childStack.Contains b → p.physical a ≠ p.physical b)
    (alias : ∀ a b, DataByte l a → l.candidates.Contains b → p.physical a = p.physical b → a = b) :
    Retained l p base s t ∧ RowFrame l (reader p t) (reader p u) ∧
      lookupAt (reader p t) l.lookup =
        {lookupAt (reader p u) l.lookup with active := peers (reader p t) l.lookup} := by
  have inside := insert_spill v target sp row
  have equal (a : Address) (hit : DataByte l a) (away : ¬l.candidates.Contains a) :
      (reader p t).byte a = (reader p u).byte a := by
    apply congrArg (fun o : Option (BitVec 8) => o.getD 0) (frame (p.physical a) _)
    rintro ⟨b,h,eq⟩
    rcases inside b h with hs | hc
    · exact stack a b hit hs eq.symm
    · exact away ((alias a b hit hc eq.symm).symm ▸ hc)
  refine ⟨⟨fun a out => (frame a ?_).trans (keep.cells a out)⟩,?_,?_⟩
  · rintro ⟨b,h,eq⟩
    exact (inside b h).elim (out b eq.symm).decoder
      (fun hc => (out b eq.symm).state ⟨candidates_state v slot b hc,.inr (.inr ⟨_,slot,.inr hc⟩)⟩)
  · exact fun a hit away => equal a hit (fun h => away ⟨idx,slot,.inr h⟩)
  · exact inserted_lookup v slot (fun a hit => equal a (.inr (.inl ((Layout.lookup_bounds v slot).1.2 a hit))))

end Discv5.NodesRecord.RISCV64
