import ImportedProofs.Discv5SendWhoareyouX86_64.MaskEffects

namespace Discv5.SendWhoareyou.X86_64

open X86 Crypto.X86_64 Crypto.Baseline Crypto.AES128CTR.X86_64
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (address_reconstruct)

set_option maxRecDepth 16384

theorem ctr_routine_bound (r : CtrRoutine) : r.offset + byteLength r.bytes ≤ literalsOffset := by
  cases r <;> decide +kernel

private theorem ctr_routines_disjoint (left right : CtrRoutine) :
    left = right ∨ left.offset + byteLength left.bytes ≤ right.offset ∨
      right.offset + byteLength right.bytes ≤ left.offset := by
  cases left <;> cases right <;> simp_all [CtrRoutine.offset, CtrRoutine.bytes] <;> decide +kernel

theorem ctr_fetch_position {base : Val} {r : CtrRoutine} {s : Cpu} {op : Instr}
    (fetched : r.fetch base s = some op) :
    ∃ i < byteLength r.bytes, s.rip = base + BitVec.ofNat 64 (r.offset + i) := by
  obtain ⟨decoded, identified, _⟩ := Option.bind_eq_some_iff.mp fetched
  let offset := (s.rip - r.address base).toNat
  have bound := r.decode_extent identified
  have positive : 0 < decoded.len := by
    unfold CtrRoutine.decode Crypto.Keccak256.instructionAt at identified
    obtain ⟨sites, scanned, found⟩ := Option.bind_eq_some_iff.mp identified
    obtain ⟨entry, selected, exactOp⟩ := Option.bind_eq_some_iff.mp found
    have chosen : entry = ((s.rip - r.address base).toNat, decoded) :=
      Prod.ext (by simpa using List.find?_some selected) (Option.some.inj exactOp)
    have member := List.mem_of_find?_eq_some selected
    rw [chosen] at member
    obtain ⟨site⟩ := Crypto.Keccak256.decodedBytes scanned member
    have nonempty : r.bytes.all (fun bytes => decide (0 < bytes.size)) = true := by
      cases r <;> decide +kernel
    have present : site.bytes ∈ r.bytes := by
      have inside : site.bytes ∈ site.before ++ site.bytes :: site.after := by simp
      exact (congrArg (fun chunks => site.bytes ∈ chunks) site.partition).mpr inside
    have chunk := (List.all_eq_true.mp nonempty) site.bytes present
    rw [← site.size]
    exact of_decide_eq_true chunk
  change offset + decoded.len ≤ byteLength r.bytes at bound
  have fit : offset < byteLength r.bytes := by omega
  refine ⟨offset, fit, ?_⟩
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  exact (address_reconstruct (r.address base) s.rip).symm

theorem ctr_fetch_unique {base : Val} {r u : CtrRoutine} {s : Cpu} {op next : Instr}
    (left : r.fetch base s = some op) (right : u.fetch base s = some next) : op = next := by
  obtain ⟨i, ib, ip⟩ := ctr_fetch_position left
  obtain ⟨j, jb, jp⟩ := ctr_fetch_position right
  have atSame : BitVec.ofNat 64 (r.offset + i) = BitVec.ofNat 64 (u.offset + j) :=
    (BitVec.add_right_inj base).mp (ip.symm.trans jp)
  have upper : literalsOffset < 2^64 := by decide +kernel
  have leftFit : r.offset + i < 2^64 := by have := ctr_routine_bound r; omega
  have rightFit : u.offset + j < 2^64 := by have := ctr_routine_bound u; omega
  have eq := congrArg BitVec.toNat atSame
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt leftFit, Nat.mod_eq_of_lt rightFit] at eq
  rcases ctr_routines_disjoint r u with rfl | lower | higher
  · exact Option.some.inj (left.symm.trans right)
  · omega
  · omega

theorem CtrScheduledRun.unique_until {base : Val} {a : Authority} {scope : BorrowScope}
    {env : Environment scope} {tick : Nat} {s out other : Cpu} {events trace : List Event}
    {continuation : Val}
    (apart : ∀ (r : CtrRoutine) (i : Nat), i < byteLength r.bytes →
      continuation ≠ base + BitVec.ofNat 64 (r.offset + i))
    (first : CtrScheduledRun base a env tick s events out)
    (second : CtrScheduledRun base a env tick s trace other)
    (returns : out.rip = continuation) (otherReturns : other.rip = continuation) :
    out = other ∧ events = trace := by
  induction first generalizing trace other with
  | nil tick s =>
    cases second with
    | nil => exact ⟨rfl, rfl⟩
    | step _ fetched =>
      obtain ⟨i, inside, site⟩ := ctr_fetch_position fetched
      exact (apart _ i inside (returns.symm.trans site)).elim
  | @step tick s out routine op tail seen live fetched form data grants race later ih =>
    cases second with
    | nil =>
      obtain ⟨i, inside, site⟩ := ctr_fetch_position fetched
      exact (apart routine i inside (otherReturns.symm.trans site)).elim
    | step _ compared _ seenOther _ _ rest =>
      obtain rfl := ctr_fetch_unique fetched compared
      obtain rfl := Option.some.inj (data.symm.trans seenOther)
      obtain ⟨same, final⟩ := ih rest returns otherReturns
      exact ⟨same, congrArg (fun rest => (s.rip, op, seen) :: rest) final⟩

end Discv5.SendWhoareyou.X86_64
