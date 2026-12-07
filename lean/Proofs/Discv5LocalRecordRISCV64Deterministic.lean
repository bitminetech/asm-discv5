import Models.Discv5LocalRecordRISCV64Replay
import Proofs.Discv5CopyRISCV64Contract

namespace Discv5.LocalRecord.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site link)
open Discv5.Bucket.RISCV64 (Placement Access)

set_option Elab.async false
set_option maxRecDepth 6000

theorem site_inside {p : Placement} {s : Machine} {base : Address} {i : Site}
    (entry : Entry p s base) (member : i ∈ sites) : (callerCode base).Contains (base + BitVec.ofNat 64 i.offset) := by
  have span := body_span entry.callerValid (off := i.offset) (width := 1) (by
    have small := (geometry member).2.1
    change i.offset + 2 ≤ 110 at small
    omega) 0 (by decide)
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using span

private theorem same_site {a b : Site} {base : Address} (one : a ∈ sites) (two : b ∈ sites)
    (samePC : base + BitVec.ofNat 64 a.offset = base + BitVec.ofNat 64 b.offset) : a = b := by
  have unique : (sites.map (·.offset)).Nodup := by decide +kernel
  have aSmall : a.offset < 110 := by have h := (geometry one).2.1; change a.offset + 2 ≤ 110 at h; omega
  have bSmall : b.offset < 110 := by have h := (geometry two).2.1; change b.offset + 2 ≤ 110 at h; omega
  have same := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp samePC)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a.offset < 2^64 by omega),
    Nat.mod_eq_of_lt (show b.offset < 2^64 by omega)] at same
  have distinct := List.pairwise_iff_getElem.mp (List.pairwise_map.mp unique)
  obtain ⟨i, hi, atI⟩ := List.mem_iff_getElem.mp one
  obtain ⟨j, hj, atJ⟩ := List.mem_iff_getElem.mp two
  rcases Nat.lt_trichotomy i j with lt | rfl | gt
  · have ex := distinct i j hi hj lt
    rw [atI, atJ] at ex
    exact (ex same).elim
  · exact atI.symm.trans atJ
  · have ex := distinct j i hj hi gt
    rw [atI, atJ] at ex
    exact (ex same.symm).elim

def BodyExit (base stop : Address) (s : Machine) : Prop :=
  ∀ site ∈ sites, base + BitVec.ofNat 64 site.offset ≠ stop →
    s.regs.get? .PC ≠ some (base + BitVec.ofNat 64 site.offset)

theorem BodyReplay.deterministic {base stop : Address} {s t u : Machine} {a b : List Access}
    (one : BodyReplay base stop s a t) (two : BodyReplay base stop s b u)
    (left : BodyExit base stop t) (right : BodyExit base stop u) : t = u ∧ a = b := by
  induction one generalizing u b with
  | done =>
    cases two with
    | done => exact ⟨rfl, rfl⟩
    | next site member pc inside _ _ _ _ => exact (left site member inside pc).elim
  | next site member pc inside _ _ effect _ ih =>
    cases two with
    | done => exact (right site member inside pc).elim
    | next other otherMem otherPC _ _ _ otherEffect rest =>
      have equal := same_site member otherMem (Option.some.inj (pc.symm.trans otherPC))
      cases equal
      cases effect.symm.trans otherEffect
      obtain ⟨state, trace⟩ := ih rest left right
      exact ⟨state, congrArg (_ :: ·) trace⟩

theorem BodyReplay.same_length {base stop : Address} {s t u : Machine} {a b : List Access}
    (one : BodyReplay base stop s a t) (two : BodyReplay base stop s b u) (length : a.length = b.length) :
    t = u ∧ a = b := by
  induction one generalizing u b with
  | done => cases two with
    | done => exact ⟨rfl, rfl⟩
    | next => simp at length
  | next site member pc _ _ _ effect _ ih =>
    cases two with
    | done => simp at length
    | next other otherMem otherPC _ _ _ otherEffect rest =>
      have equal := same_site member otherMem (Option.some.inj (pc.symm.trans otherPC))
      cases equal
      cases effect.symm.trans otherEffect
      obtain ⟨state, trace⟩ := ih rest (Nat.succ.inj length)
      exact ⟨state, congrArg (_ :: ·) trace⟩

theorem body_exits {p : Placement} {s t : Machine} {base dest : Address}
    (entry : Entry p s base) (pc : t.regs.get? .PC = some dest)
    (outside : ¬(callerCode base).Contains dest) : BodyExit base (link s) t := by
  intro site member _ matchPC
  have equal := Option.some.inj (matchPC.symm.trans pc)
  exact outside (equal ▸ site_inside entry member)

private theorem copy_exits {p : Placement} {s t : Machine} {base : Address}
    (entry : Entry p s base) (pc : t.regs.get? .PC = some (copyPC base)) : BodyExit base (link s) t := by
  apply body_exits entry pc
  intro owned
  have lower := entry.codeBelow
  have nat : (copyPC base).toNat = base.toNat - 2352 := BitVec.toNat_sub_of_le lower
  change base.toNat ≤ (copyPC base).toNat ∧ _ at owned
  omega

private theorem return_exits {base stop : Address} {s : Machine}
    (pc : s.regs.get? .PC = some stop) : BodyExit base stop s :=
  fun _ _ before equal => before (Option.some.inj (equal.symm.trans pc))

theorem Completed.unique {p : Placement} {s t u : Machine} {base : Address}
    {a b : Transcript} (entry : Entry p s base)
    (one : Completed base s t a) (two : Completed base s u b) : t = u ∧ a = b := by
  have copyNotLink : copyPC base ≠ link s := by
    intro eq
    have copyHere : (Discv5.Copy.RISCV64.codeRegion (copyPC base)).Contains (copyPC base) := by
      change (copyPC base).toNat ≤ (copyPC base).toNat ∧ (copyPC base).toNat < (copyPC base).toNat + 20
      omega
    exact entry.linkApart.1 (.inr (eq ▸ copyHere))
  cases one with
  | short body stop =>
    cases two with
    | short other stop' =>
      obtain ⟨state, trace⟩ := body.deterministic other (return_exits stop) (return_exits stop')
      exact ⟨state, by rw [trace]⟩
    | copied before pc _ _ _ _ =>
      obtain ⟨rfl, _⟩ := body.deterministic before (return_exits stop) (copy_exits entry pc)
      exact (copyNotLink (Option.some.inj (pc.symm.trans stop))).elim
  | copied before pc _ called after stop =>
    cases two with
    | short body stop' =>
      obtain ⟨rfl, _⟩ := before.deterministic body (copy_exits entry pc) (return_exits stop')
      exact (copyNotLink (Option.some.inj (pc.symm.trans stop'))).elim
    | copied before' pc' _ called' after' stop' =>
      obtain ⟨rfl, head⟩ := before.deterministic before' (copy_exits entry pc) (copy_exits entry pc')
      obtain ⟨rfl, copy⟩ := Discv5.Copy.RISCV64.retires_first_unique called.retires called'.retires
        called.returns called'.returns called.first called'.first
      obtain ⟨state, tail⟩ := after.deterministic after' (return_exits stop) (return_exits stop')
      exact ⟨state, by rw [head, copy, tail]⟩

end Discv5.LocalRecord.RISCV64
