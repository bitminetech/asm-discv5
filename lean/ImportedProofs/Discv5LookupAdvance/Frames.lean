import ImportedProofs.Discv5LookupAdvance.Octets

namespace Discv5.LookupAdvance
open CandidateInsert (Candidate)
open RequestDispatch
open SendMessage (Layout)
open Arm64 (Memory)

set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

open Crypto.Baseline (Region)
open SendMessage (Within offset_within)
open SendMessage.Layout (atOffset)
open Reply (upper)
open NodesSend (level nested)

def childFrame (l : Layout) : Region := ⟨l.sp,(upper l).bytes⟩

variable {l : Layout} {d : SendMessage.Input} {code : Word → Prop} {q : Word}

theorem prefix32 {r : Region} (ok : Within r l.stateArea) (fit : 32 ≤ r.bytes) :
    Within ⟨r.base,32⟩ l.stateArea := by
  have prefixArea := (offset_within (off := 0) (n := 32) ok.1 fit (by decide)).trans ok
  simpa only [atOffset,BitVec.add_zero] using prefixArea

theorem target_region (v : l.Valid d) (k : Fin 4) :
    Within ⟨(lookupArea l k).base,32⟩ l.stateArea :=
  prefix32 (lookup_inside v k) (by change 32 ≤ 1848; decide)

theorem peer_region (v : l.Valid d) (k : Fin 4) (j : Fin 16) :
    Within ⟨(candidateArea l k j).base,32⟩ l.stateArea := by
  have area := lookup_inside v k
  rw [← node_base]
  exact prefix32 ((node_in j area.1).trans area) (by change 32 ≤ 104; decide)

theorem Envelope.child_valid (g : Envelope l code) : (childFrame l).Valid := by
  change l.sp.toNat + (upper l).bytes ≤ 2^64
  have := g.top
  omega

theorem child_nested (g : Space l d (loan l code)) (hit : (childFrame l).Contains q) :
    nested l q := by
  change l.sp.toNat ≤ q.toNat ∧ q.toNat < l.sp.toNat + (upper l).bytes at hit
  by_cases above : (upper l).base.toNat ≤ q.toNat
  · left
    exact ⟨above,by have := g.upper_base; omega⟩
  · right
    have b : l.stack.base.toNat = l.sp.toNat - l.depth :=
      Layout.stack_start g.valid (Nat.le_refl _)
    have size : l.stack.bytes = l.depth + l.linkBytes := rfl
    have room := g.valid.stackRoom
    have := g.upper_base
    unfold Crypto.Baseline.Region.Contains
    omega

theorem child_apart (g : Space l d (loan l code)) (hit : (childFrame l).Contains q) :
    ¬ l.stateArea.Contains q := fun state =>
  (data_region g (.inl state)).2.2 (child_nested g hit)

theorem child_top (l : Layout) :
    level l - BitVec.ofNat 64 (upper l).bytes = l.sp := BitVec.add_sub_cancel _ _

theorem Envelope.child_aligned (e : Envelope l code) (g : Space l d (loan l code)) :
    (level l).toNat % 16 = l.linkBytes := by
  rw [e.level_nat]
  have align := g.valid.stackAlign
  unfold upper
  cases l.isa <;> simp only <;> omega

theorem link_inside (e : Envelope l code) (g : Space l d (loan l code))
    (arch : l.isa = .x86_64) : Within ⟨level l,8⟩ (upper l) := by
  have eq : l.linkBytes = 8 := by unfold Layout.linkBytes; rw [arch]; rfl
  have size : (upper l).bytes = 64 := by unfold upper; rw [arch]
  have base := e.level_nat
  have top := e.top
  have low := g.upper_base
  constructor
  · change (level l).toNat + 8 ≤ 2^64
    omega
  · intro q hit
    change (level l).toNat ≤ q.toNat ∧ q.toNat < (level l).toNat + 8 at hit
    exact ⟨by omega,by omega⟩

end Discv5.LookupAdvance
