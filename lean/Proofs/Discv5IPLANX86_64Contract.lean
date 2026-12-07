import Proofs.Discv5IPLANX86_64Entry
import Proofs.Discv5IPLANX86_64Memory
import Requirements.Discv5IPLANX86_64

namespace Discv5.IPLAN.X86_64
open X86 Discv5.Baseline

set_option maxRecDepth 2048

private theorem offset_small : ∀ i : Site, offsets[i.val]! < Image.x86_64.length := by
  decide +kernel

private theorem width_small :
    ∀ i : Site, offsets[i.val]! + (instructionAt i).len ≤ Image.x86_64.length := by
  decide +kernel

private theorem strictly_sorted : offsets.Pairwise (· < ·) := by
  decide +kernel

private theorem site_unique {base : Val} {i j : Site} (same : pcAt base i = pcAt base j) : i = j := by
  have eq := BitVec.add_right_inj base |>.mp same
  have offset := congrArg BitVec.toNat eq
  change (BitVec.ofNat 64 offsets[i.val]!).toNat = (BitVec.ofNat 64 offsets[j.val]!).toNat at offset
  have left := Nat.lt_trans (offset_small i) (by decide : Image.x86_64.length < 2^64)
  have right := Nat.lt_trans (offset_small j) (by decide : Image.x86_64.length < 2^64)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt left, Nat.mod_eq_of_lt right] at offset
  have ordered := List.pairwise_iff_getElem.mp strictly_sorted
  have increase (a b : Site) (before : a.val < b.val) :
      offsets[a.val]! < offsets[b.val]! := by
    rw [getElem!_pos offsets a.val a.isLt, getElem!_pos offsets b.val b.isLt]
    exact ordered a.val b.val a.isLt b.isLt before
  apply Fin.ext
  by_cases same : i.val = j.val
  · exact same
  · rcases Nat.lt_or_gt_of_ne same with lt | gt
    · exact ((Nat.ne_of_lt (increase i j lt)) offset).elim
    · exact ((Nat.ne_of_lt (increase j i gt)) offset.symm).elim

private theorem records_eq {base : Val} {left right : List Observation}
    (lSites : ∀ e ∈ left, AtSite base e) (rSites : ∀ e ∈ right, AtSite base e)
    (pcs : left.map Observation.pc = right.map Observation.pc)
    (reads : left.filterMap Observation.read = right.filterMap Observation.read) : left = right := by
  induction left generalizing right with
  | nil => cases right <;> simp_all
  | cons a left ih =>
    cases right with
    | nil => simp at pcs
    | cons b right =>
      obtain ⟨pc, restPCs⟩ := List.cons.inj pcs
      obtain ⟨i, li, wi, ri⟩ := lSites _ List.mem_cons_self
      obtain ⟨j, rj, wj, rj'⟩ := rSites _ List.mem_cons_self
      have index : i = j := site_unique (li.symm.trans (pc.trans rj))
      subst j
      have sameWidth := wi.trans wj.symm
      have shape := ri.trans rj'.symm
      have agree : a.read = b.read ∧ left.filterMap Observation.read = right.filterMap Observation.read := by
        cases ha : a.read <;> cases hb : b.read
        all_goals simp only [ha, hb, Option.isSome_none, Option.isSome_some] at shape
        · exact ⟨rfl, by simpa only [List.filterMap_cons, ha, hb] using reads⟩
        · contradiction
        · contradiction
        · have pair := List.cons.inj (by simpa only [List.filterMap_cons, ha, hb] using reads)
          exact ⟨congrArg some pair.1, pair.2⟩
      have head : a = b := by
        have eq := agree.1
        cases a
        cases b
        cases pc
        cases sameWidth
        cases eq
        rfl
      have rest := ih (fun e h => lSites e (List.mem_cons_of_mem _ h))
        (fun e h => rSites e (List.mem_cons_of_mem _ h)) restPCs agree.2
      rw [head, rest]

private theorem contains_offset (r : Region) (valid : r.Valid) (i : Nat) (inside : i < r.size) :
    r.Contains (r.base + BitVec.ofNat 64 i) := by
  unfold Region.Valid at valid
  have bound : i < 2^64 := by omega
  have total : r.base.toNat + i < 2^64 := by omega
  unfold Region.Contains
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound, Nat.mod_eq_of_lt total]
  omega

theorem codeByte {s : Cpu} {g : Grants} (entry : Entry g s) (i : Nat)
    (inside : i < Image.x86_64.length) : (code s).Contains (s.rip + BitVec.ofNat 64 i) :=
  contains_offset (code s) entry.codeValid i inside

private theorem endpointByte {s : Cpu} {g : Grants} (entry : Entry g s)
    (off k : Nat) (beginning : 8 ≤ off) (inside : off + k < 32) :
    (input s).Contains (s.regs.rdi + (BitVec.ofNat 64 off + BitVec.ofNat 64 k)) := by
  have span := entry.endpointValid
  change s.regs.rdi.toNat + 32 ≤ 2^64 at span
  have base : (s.regs.rdi + (8 : Val)).toNat = s.regs.rdi.toNat + 8 := by
    rw [BitVec.toNat_add]
    change (s.regs.rdi.toNat + 8) % 2^64 = _
    exact Nat.mod_eq_of_lt (by omega)
  have valid : (input s).Valid := by
    unfold Region.Valid input
    change (s.regs.rdi + (8 : Val)).toNat + 24 ≤ 2^64
    omega
  have granted := contains_offset (input s) valid (off + k - 8) (by
    change off + k - 8 < 24
    omega)
  have shift : BitVec.ofNat 64 off + BitVec.ofNat 64 k =
      (8 : Val) + BitVec.ofNat 64 (off + k - 8) := by
    rw [← BitVec.ofNat_add, show (8 : Val) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
    congr 1
    omega
  rw [shift, ← BitVec.add_assoc]
  exact granted

private theorem inputs_read {s : Cpu} {g : Grants} (entry : Entry g s) {p : Val} {n : Nat}
    (observed : (p, n) ∈ publicReads s.regs.rdi (inputFamily s) (inputAddress s))
    (i : Nat) (inside : i < n) : (input s).Contains (p + BitVec.ofNat 64 i) := by
  have member : (p, n) ∈
      [(s.regs.rdi + 8, 8), (s.regs.rdi + 16, 1), (s.regs.rdi + 16 + 1, 1),
       (s.regs.rdi + 16, 8), (s.regs.rdi + 16 + 8, 8),
       (s.regs.rdi + 16 + 12, 1), (s.regs.rdi + 16 + 12 + 1, 1)] := by
    unfold publicReads at observed
    simp only [v4Reads, v6Reads, v6NonzeroReads, v6LinkLocalReads, v6ZeroReads, v6MappedReads] at observed
    repeat' (split at observed)
    all_goals
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at observed ⊢
      grind only

  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h | h | h | h
  all_goals
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    repeat' rw [BitVec.add_assoc s.regs.rdi]
    first
    | exact endpointByte entry 8 i (by decide) (by omega)
    | exact endpointByte entry 16 i (by decide) (by omega)
    | exact endpointByte entry 17 i (by decide) (by omega)
    | exact endpointByte entry 24 i (by decide) (by omega)
    | exact endpointByte entry 28 i (by decide) (by omega)
    | exact endpointByte entry 29 i (by decide) (by omega)

private theorem live_entry {g : Grants} {s : Cpu} (entry : Entry g s) :
    Live s.rip (continuation s) s := by
  refine ⟨entry.loaded, entry.running, ?_, ?_, entry.canonicalReturn⟩
  · intro i same
    exact entry.returnOutside (same ▸ codeByte entry _ (offset_small i))
  · intro i
    exact (entry.codeGrant _ (codeByte entry _ (offset_small i))).1

theorem baselineRun {g : Grants} {s : Cpu} (entry : Entry g s) :
    ∃ t trace, Completed s t trace ∧
      Segment s.rip (continuation s) s t trace (plan (inputFamily s) (inputAddress s)).slots ∧
      t.regs.rax = reference (inputFamily s) (inputAddress s) ∧
      t.regs.rsp = s.regs.rsp + 8 ∧ trace.length ≤ 32 ∧
      trace.filterMap Observation.read = publicReads s.regs.rdi (inputFamily s) (inputAddress s) ++ [(s.regs.rsp, 8)] := by
  have start : s.rip = pcAt s.rip 0 := by
    change s.rip = s.rip + 0#64
    rw [BitVec.add_zero]
  obtain ⟨t, trace, segment, returned, result, stack, fits, reads⟩ :=
    execute (live_entry entry) start rfl entry.familyValid
  rw [branches_reference] at result
  have running := congrArg Cpu.ms segment.keep
  exact ⟨t, trace, ⟨segment.replay, returned, running.trans entry.running⟩, segment, result, stack, fits, reads⟩

theorem runGrants {g : Grants} {s t : Cpu} {trace : List Observation} (entry : Entry g s)
    (finished : Completed s t trace) :
    (∀ event ∈ trace, Granted g s event) ∧ t.mem = s.mem := by
  obtain ⟨u, expected, endRun, segment, _, _, _, reads⟩ := baselineRun entry
  obtain ⟨rfl, rfl⟩ := endRun.1.unique finished.1 endRun.2.1 finished.2.1
  have memory : (kept u).mem = (kept s).mem := congrArg Cpu.mem segment.keep
  refine ⟨?_, memory⟩
  intro event member
  refine ⟨segment.events event member, ?_, ?_⟩
  · obtain ⟨i, atPC, width, _⟩ := segment.events event member
    intro k inside
    rw [atPC]
    unfold pcAt
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have small := width_small i
    have image := codeByte entry (offsets[i.val]! + k) (by omega)
    exact ⟨image, entry.codeGrant _ image⟩
  · intro p n read i fits
    have touch : (p, n) ∈ expected.filterMap Observation.read :=
      List.mem_filterMap.mpr ⟨event, member, read⟩
    rw [reads] at touch
    rcases List.mem_append.mp touch with inputByte | slot
    · have covered := inputs_read entry inputByte i fits
      exact ⟨Or.inl covered, entry.inputGrant _ covered⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp slot)
      have covered := contains_offset (stack s) entry.stackValid i fits
      exact ⟨Or.inr covered, entry.stackGrant _ covered⟩

theorem public_run_equal {ga gb : Grants} {a b af bf : Cpu} {ta tb : List Observation}
    (ea : Entry ga a) (eb : Entry gb b) (pub : PublicEq a b)
    (left : Completed a af ta) (right : Completed b bf tb) :
    ta = tb ∧ af.rip = bf.rip := by
  obtain ⟨ae, at', aend, arun, _, _, _, aread⟩ := baselineRun ea
  obtain ⟨be, bt', bend, brun, _, _, _, bread⟩ := baselineRun eb
  obtain ⟨rfl, rfl⟩ := aend.1.unique left.1 aend.2.1 left.2.1
  obtain ⟨rfl, rfl⟩ := bend.1.unique right.1 bend.2.1 right.2.1
  refine ⟨?_, left.2.1.trans (pub.link.trans right.2.1.symm)⟩
  apply records_eq (base := a.rip) arun.events (by rw [pub.pc]; exact brun.events)
  · rw [arun.pcs, brun.pcs, pub.pc, pub.family, pub.address]
  · rw [aread, bread, pub.endpoint, pub.family, pub.address, pub.sp]

end Discv5.IPLAN.X86_64
