import ImportedProofs.Discv5SendMessage.Transfer

namespace Discv5.SendMessage
open Crypto.Baseline (Address Region)
open Layout (atOffset)
open Crypto.ARM64.Imported (caller_region_contains_offset)

variable {l : Layout} {i : Input}

theorem private_read {r : Region} (loan : Layout.ReadLoan l r)
    (q : Address) (h : r.Contains q) : privateArea l q :=
  loan.contained.elim (fun st => .inr (.inl (st.2 q h))) (fun sc => .inr (.inr (.inl (sc.2 q h))))

theorem stack_read_disjoint (v : l.Valid i) {r : Region} (loan : Layout.ReadLoan l r) :
    l.stack.Disjoint r :=
  loan.contained.elim (fun st => st.right v.stackState) (fun sc => sc.right v.stackScratch)

def contextWord (l : Layout) := atOffset l.scratch 8 8

theorem lookup_areas (v : l.Valid i) :
    (l.scratch.base.toNat + 16 ≤ 2^64) ∧
    (l.state.toNat + SessionFind.sessionsOffset + SessionFind.slotCount * SessionFind.slotSize ≤ 2^64) ∧
    Within (contextWord l) l.scratch ∧
    l.sessionArea.base.toNat % 8 = 0 ∧ (contextWord l).base.toNat % 8 = 0 ∧
    l.target.bytes = 32 ∧ l.endpoint.bytes = 32 := by
  have room := v.room
  have enough : l.scratch.base.toNat + l.scratch.bytes ≤ 2^64 := v.scratch.1
  have state : l.state.toNat + 245392 ≤ 2^64 := v.state.1
  refine ⟨by omega,?_,offset_within v.scratch.1 (by omega) (by decide),?_,?_,?_,?_⟩
  · change l.state.toNat + 200112 + 256*112 ≤ 2^64
    omega
  · exact (offset_aligned (off := 200112) (n := 112*256) v.state
      (by change 200112+112*256 ≤ 245392; decide) (by decide) (by decide)).2
  · exact (offset_aligned (off := 8) (n := 8) v.scratch (by omega) (by decide) (by decide)).2
  · unfold Layout.target
    cases l.origin <;> rfl
  · unfold Layout.endpoint
    cases l.origin <;> rfl

theorem stack_link_separate (v : l.Valid i) {depth : Nat} (fits : depth ≤ l.frame.depth)
    {q : Address} (member : (Region.mk (l.childSP - BitVec.ofNat 64 depth) depth).Contains q) :
    ¬ (Region.mk l.childSP 8).Contains q := by
  have lower := child_lower v fits
  have capacity := l.childSP.isLt
  have diff : (l.childSP-BitVec.ofNat 64 depth).toNat = l.childSP.toNat-depth := by
    rw [BitVec.toNat_sub_of_le]
    · rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    · rw [BitVec.le_def,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      omega
  simp only [Region.Contains] at member ⊢
  omega

end Discv5.SendMessage
