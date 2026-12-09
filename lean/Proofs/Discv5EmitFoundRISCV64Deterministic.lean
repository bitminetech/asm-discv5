import Proofs.Discv5EmitFoundRISCV64Payload
import Proofs.Discv5EmitFoundRISCV64Reject
import Proofs.Discv5CopyRISCV64Contract

namespace Discv5.EmitFound.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site link)
open Discv5.Bucket.RISCV64 (Placement Access savedGpr)

set_option Elab.async false
set_option maxRecDepth 6000

theorem site_inside {p : Placement} {s : Machine} {actual : Nat} {base : Address} {i : Site}
    (entry : Entry p actual s base) (member : i ∈ sites) : (callerCode base).Contains (base + BitVec.ofNat 64 i.offset) := by
  have span := body_span entry.callerValid (off := i.offset) (width := 1) (by
    have small := (geometry member).2.1
    change i.offset + 2 ≤ 134 at small
    omega) 0 (by decide)
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using span

private theorem same_site {a b : Site} {base : Address} (one : a ∈ sites) (two : b ∈ sites)
    (samePC : base + BitVec.ofNat 64 a.offset = base + BitVec.ofNat 64 b.offset) : a = b := by
  have unique : (sites.map (·.offset)).Nodup := by decide +kernel
  have aSmall : a.offset < 136 := by have h := (geometry one).2.1; change a.offset + 2 ≤ 134 at h; omega
  have bSmall : b.offset < 136 := by have h := (geometry two).2.1; change b.offset + 2 ≤ 134 at h; omega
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

theorem body_exits {p : Placement} {s t : Machine} {actual : Nat} {base dest : Address}
    (entry : Entry p actual s base) (pc : t.regs.get? .PC = some dest)
    (outside : ¬(callerCode base).Contains dest) : BodyExit base (link s) t := by
  intro site member _ matchPC
  have equal := Option.some.inj (matchPC.symm.trans pc)
  exact outside (equal ▸ site_inside entry member)

private theorem action_exits {p : Placement} {s t : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (pc : t.regs.get? .PC = some (actionPC base)) : BodyExit base (link s) t := by
  apply body_exits entry pc
  intro owned
  have code := entry.codeBelow
  have nat := action_pc_nat entry
  change base.toNat ≤ (actionPC base).toNat ∧ _ at owned
  omega

private theorem copy_exits {p : Placement} {s t : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (pc : t.regs.get? .PC = some (copyPC base)) : BodyExit base (link s) t := by
  apply body_exits entry pc
  intro owned
  have lower := entry.codeBelow
  have nat : (copyPC base).toNat = base.toNat - 9184 := BitVec.toNat_sub_of_le lower
  change base.toNat ≤ (copyPC base).toNat ∧ _ at owned
  omega

private theorem return_exits {base stop : Address} {s : Machine}
    (pc : s.regs.get? .PC = some stop) : BodyExit base stop s :=
  fun _ _ before equal => before (Option.some.inj (equal.symm.trans pc))

theorem replay_to_action {p : Placement} {s t : Machine} {actual : Nat} {base : Address} {trace : List Access}
    (entry : Entry p actual s base) (body : BodyReplay base (link s) s trace t)
    (pc : t.regs.get? .PC = some (actionPC base)) : t = actionStart p s base ∧ trace = enterActionTrace s base := by
  obtain ⟨ran, ready⟩ := prepare_action entry
  exact body.deterministic ran (action_exits entry pc) (action_exits entry ready.pc)

private theorem same_action {p : Placement} {s a b c d : Machine} {actual : Nat} {base : Address}
    {head next : List Access} {left right : Discv5.Action.RISCV64.Transcript}
    (action : CheckedAction) (entry : Entry p actual s base)
    (preA : BodyReplay base (link s) s head a) (pcA : a.regs.get? .PC = some (actionPC base))
    (preC : BodyReplay base (link s) s next c) (pcC : c.regs.get? .PC = some (actionPC base))
    (one : Discv5.Action.RISCV64.Completed (actionPC base) a b left)
    (two : Discv5.Action.RISCV64.Completed (actionPC base) c d right) : head = next ∧ b = d ∧ left = right := by
  obtain ⟨rfl, headEq⟩ := replay_to_action entry preA pcA
  obtain ⟨rfl, nextEq⟩ := replay_to_action entry preC pcC
  obtain ⟨t, trace, _, _, unique⟩ := action.termination p actual (actionStart p s base) (actionPC base) (action_entry entry)
  obtain ⟨l, lt⟩ := unique b left one
  obtain ⟨r, rt⟩ := unique d right two
  exact ⟨headEq.trans nextEq.symm, l.trans r.symm, lt.trans rt.symm⟩

theorem Completed.unique {p : Placement} {s t u : Machine} {actual : Nat} {base : Address}
    {a b : Transcript} (action : CheckedAction) (entry : Entry p actual s base)
    (one : Completed base s t a) (two : Completed base s u b) : t = u ∧ a = b := by
  cases one with
  | dropped before pc _ called zero mid len _ after stop =>
    cases two with
    | dropped before' pc' _ called' _ mid' len' _ after' stop' =>
      obtain ⟨head, rfl, act⟩ := same_action action entry before pc before' pc' called called'
      obtain ⟨rfl, branch⟩ := mid.same_length mid' (len.trans len'.symm)
      obtain ⟨state, tail⟩ := after.deterministic after' (return_exits stop) (return_exits stop')
      exact ⟨state, by rw [head, act, branch, tail]⟩
    | emitted before' pc' _ called' nz _ _ _ _ _ _ _ _ _ _ =>
      obtain ⟨_, rfl, _⟩ := same_action action entry before pc before' pc' called called'
      exact (nz zero).elim
  | emitted before pc _ called nz mid pcCopy _ copied middle pcCopy2 _ copied2 after stop =>
    cases two with
    | dropped before' pc' _ called' zero _ _ _ _ _ =>
      obtain ⟨_, rfl, _⟩ := same_action action entry before pc before' pc' called called'
      exact (nz zero).elim
    | emitted before' pc' _ called' _ mid' pcCopy' _ copied' middle' pcCopy2' _ copied2' after' stop' =>
      obtain ⟨head, rfl, act⟩ := same_action action entry before pc before' pc' called called'
      obtain ⟨rfl, first⟩ := mid.deterministic mid' (copy_exits entry pcCopy) (copy_exits entry pcCopy')
      obtain ⟨rfl, idEvents⟩ := Discv5.Copy.RISCV64.retires_first_unique copied.retires copied'.retires
        copied.returns copied'.returns copied.first copied'.first
      obtain ⟨rfl, second⟩ := middle.deterministic middle' (copy_exits entry pcCopy2) (copy_exits entry pcCopy2')
      obtain ⟨rfl, dataEvents⟩ := Discv5.Copy.RISCV64.retires_first_unique copied2.retires copied2'.retires
        copied2.returns copied2'.returns copied2.first copied2'.first
      obtain ⟨state, tail⟩ := after.deterministic after' (return_exits stop) (return_exits stop')
      exact ⟨state, by rw [head, act, first, idEvents, second, dataEvents, tail]⟩

theorem completed_reference {p : Placement} {s t : Machine} {actual : Nat} {base : Address} {trace : Transcript}
    (action : CheckedAction) (copy : CheckedCopy) (entry : Entry p actual s base)
    (done : Completed base s t trace) : ∀ record, Cache p s record → Result p s t record := by
  by_cases fits : Fits p s
  · obtain ⟨u, other, run, result⟩ := run_emitted_reference action copy entry fits
    have same := (Completed.unique action entry done run).1
    rw [same]
    exact result
  · obtain ⟨u, other, run, result⟩ := run_reject_reference action entry fits
    have same := (Completed.unique action entry done run).1
    rw [same]
    exact result

theorem run {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (action : CheckedAction) (copy : CheckedCopy) (entry : Entry p actual s base) :
    ∃ t trace, Completed base s t trace ∧ trace.length ≤ 5000 ∧
      (∀ record, Cache p s record → Result p s t record) ∧ Frame p s t ∧
      t.regs.get? .PC = some (link s) ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧
      ∀ i < 13, savedGpr t i = savedGpr s i := by
  by_cases fits : Fits p s
  · obtain ⟨t, trace, done, bound, frame, abi⟩ := run_emitted action copy entry fits
    exact ⟨t, trace, done, bound, completed_reference action copy entry done, frame, abi⟩
  · obtain ⟨t, trace, done, bound, _, frame, abi⟩ := run_reject action entry fits
    exact ⟨t, trace, done, bound, completed_reference action copy entry done, frame, abi⟩

end Discv5.EmitFound.RISCV64
