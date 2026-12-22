import Proofs.Discv5ChallengeFindRISCV64Data
import Proofs.Discv5ChallengeFindRISCV64Control
import Proofs.Discv5ByteEqualRISCV64Replay

namespace Discv5.ChallengeFind.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view jump_link)

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 2080000
set_option linter.unusedSimpArgs false

abbrev CheckedCompare := Discv5.Requirements.ByteEqual.RISCV64.Expected

def compareEvents (base a b : Address) : List Access :=
  (Discv5.Model.ByteEqual.RISCV64.callTrace (target base) a b 32).map childAccess

private theorem child_frame {p : Placement} {s t u : Machine} (frame : Frame p s t)
    (keeps : Discv5.Model.ByteEqual.RISCV64.Preserves t u) : Frame p s u := by
  have saved : Kept t u := by
    refine ⟨?_, keeps.tags, keeps.output, keeps.counter, keeps.choice⟩
    intro r fixed
    apply keeps.registers
    cases r <;> simp_all only [volatile, Discv5.Model.ByteEqual.RISCV64.writable, Bool.true_eq_false]
  refine ⟨⟨frame.stable.1.trans saved, frame.stable.2.trans (.same keeps.memory)⟩, ?_⟩
  intro addr outside
  rw [keeps.memory]
  exact frame.outside addr outside

private theorem child_pc_span {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) {site : Discv5.LoadBE.RISCV64.Site}
    (member : site ∈ Discv5.Model.ByteEqual.RISCV64.sites) :
    (calleeCode base).Contains (target base + BitVec.ofNat 64 site.offset) := by
  have bound := (Discv5.Model.ByteEqual.RISCV64.site_bounds member).1
  apply Discv5.Model.ByteEqual.RISCV64.region_contains_offset _ entry.calleeValid
  change site.offset < Discv5.Model.ByteEqual.RISCV64.executableExtent
  omega

private theorem inline_compare {p : Placement} {initial s t : Machine} {base : Address}
    {trace : List Discv5.Model.ByteEqual.RISCV64.Observation} (entry : Entry p initial base)
    (run : Discv5.Model.ByteEqual.RISCV64.Replay (target base) s trace t) :
    Replay base (link initial) s (trace.map childAccess) t := by
  induction run with
  | done => exact .done _
  | next site member pc fetched decoded retired _ ih =>
    have away (h : target base + BitVec.ofNat 64 site.offset = link initial) : False :=
      entry.linkApart.1 (.inr (h ▸ child_pc_span entry member))
    exact .callee site member pc away fetched decoded retired ih

private theorem point_offset {r : Region} {p : Address} (h : r.Contains p) :
    ∃ i < r.size, r.base + BitVec.ofNat 64 i = p := by
  let i := p.toNat - r.base.toNat
  change r.base.toNat ≤ p.toNat ∧ p.toNat < r.base.toNat + r.size at h
  refine ⟨i, by unfold i; omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  have bound := p.isLt
  have small : i < 2^64 := by unfold i; omega
  have eq : r.base.toNat + i = p.toNat := by unfold i; omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, eq, Nat.mod_eq_of_lt bound]

def slotBytes (p : Placement) (s : Machine) (i : Nat) (ep : Bool) : Nat → BitVec 8 :=
  if ep then (slotData p s i).endpoint else (slotData p s i).identifier

def inputLease (s : Machine) (ep : Bool) : Region := if ep then endpointLoan s else needleLoan s

theorem resume_site (base : Address) (ep : Bool) : resume base ep = sitePC base (afterCompare ep) := by
  cases ep <;> rfl

theorem resume_inside {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) (ep : Bool) :
    (callerCode base).Contains (resume base ep) := by
  cases ep
  · have h := body_span entry.callerValid (off := 98) (width := 1) (by decide) 0 (by decide)
    simpa [resume] using h
  · have h := body_span entry.callerValid (off := 114) (width := 1) (by decide) 0 (by decide)
    simpa [resume] using h

theorem field_bytes {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    {index j : Nat} (present : index < slotCount) (ep : Bool) (inside : j < 32) :
    (tableLoan p s).Contains (slotAddress (table p s) index + fieldOffset ep + BitVec.ofNat 64 j) := by
  cases ep
  · exact table_span entry present (off := 0) (width := 32) (by decide) j inside
  · exact table_span entry present (off := 32) (width := 32) (by decide) j inside

theorem input_bytes {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (ep : Bool) {j : Nat} (inside : j < 32) :
    DataBytes p s (peer s ep + BitVec.ofNat 64 j) := by
  cases ep
  · exact .inr (.inl (Discv5.Model.ByteEqual.RISCV64.region_contains_offset _ entry.needleValid j inside))
  · exact .inr (.inr (Discv5.Model.ByteEqual.RISCV64.region_contains_offset _ entry.endpointValid j inside))

private theorem actualChildEntry {p : Placement} {initial child : Machine} {base : Address}
    (entry : Entry p initial base) (frame : Frame p initial child) (ep : Bool) (index : Nat) (present : index < slotCount)
    (pc : child.regs.get? .PC = some (target base)) (sp : child.regs.get? .x2 = some (stack initial).base)
    (left : child.regs.get? .x10 = some (slotAddress (table p initial) index + fieldOffset ep))
    (right : child.regs.get? .x11 = some (peer initial ep)) (size : child.regs.get? .x12 = some 32#64)
    (back : child.regs.get? .x1 = some (resume base ep)) :
    Discv5.Requirements.ByteEqual.RISCV64.Entry (view p child) child := by
  let a := slotAddress (table p initial) index + fieldOffset ep
  have start : Discv5.Model.ByteEqual.RISCV64.pc child = target base := by
    change (child.regs.get? .PC).getD 0 = _
    rw [pc]
    rfl
  have aEq : Discv5.Model.ByteEqual.RISCV64.left child = a := by
    change (child.regs.get? .x10).getD 0 = _
    rw [left]
    rfl
  have bEq : Discv5.Model.ByteEqual.RISCV64.right child = peer initial ep := by
    change (child.regs.get? .x11).getD 0 = _
    rw [right]
    rfl
  have nEq : Discv5.Model.ByteEqual.RISCV64.remaining child = 32#64 := by
    change (child.regs.get? .x12).getD 0 = _
    rw [size]
    rfl
  have linkEq : Discv5.Model.ByteEqual.RISCV64.link child = resume base ep := by
    change (child.regs.get? .x1).getD 0 = _
    rw [back]
    rfl
  have leftExtent : Discv5.Requirements.ByteEqual.RISCV64.leftExtent child = ⟨a, 32⟩ := by
    unfold Discv5.Requirements.ByteEqual.RISCV64.leftExtent Discv5.Requirements.ByteEqual.RISCV64.count
    rw [aEq, nEq]
    rfl
  have rightExtent : Discv5.Requirements.ByteEqual.RISCV64.rightExtent child = inputLease initial ep := by
    unfold Discv5.Requirements.ByteEqual.RISCV64.rightExtent Discv5.Requirements.ByteEqual.RISCV64.count
    rw [bEq, nEq]
    cases ep <;> rfl
  have calleeAligned : (target base).toNat % 4 = 0 := by
    change (base - 6240#64).toNat % 4 = 0
    rw [BitVec.toNat_sub_of_le entry.calleeBelow, show (6240#64).toNat = 6240 from rfl]
    have low := entry.calleeBelow
    have align := entry.alignment
    omega
  have callerResume := resume_inside entry ep
  have resumeAligned : Sail.BitVec.access (resume base ep) 0 = 0#1 :=
    by rw [resume_site]; exact site_aligned entry (afterCompare ep)
  have stackAligned : (stack initial).base.toNat % 16 = 0 := by
    change (stackPointer initial - 112#64).toNat % 16 = 0
    rw [BitVec.toNat_sub_of_le entry.stackLower, show (112#64).toNat = 112 from rfl]
    have low := entry.stackLower
    have align := entry.stackAligned
    omega
  have loans {addr : Address} (read : (Region.mk a 32).Contains addr ∨ (inputLease initial ep).Contains addr) :
      DataBytes p initial addr := by
    rcases read with l | r
    · obtain ⟨i, hi, eq⟩ := point_offset l
      exact .inl (eq ▸ field_bytes entry present ep hi)
    · cases ep
      · exact .inr (.inl r)
      · exact .inr (.inr r)
  have still {s : Machine} (safe : Discv5.Model.ByteEqual.RISCV64.Preserves child s) : Stable p initial s :=
    (child_frame frame safe).stable
  have sameView {s : Machine} (safe : Discv5.Model.ByteEqual.RISCV64.Preserves child s) :
      view p s = view p child := by
    unfold view
    rw [safe.memory]
  have status : ∃ ms, child.regs.get? .mstatus = some ms ∧ _get_Mstatus_MPRV ms = 0#1 := by
    obtain ⟨ms, _, value, mprv, _⟩ := entry.platform.dataProfile child frame.stable
    exact ⟨ms, value, mprv⟩
  have boundary : Discv5.Model.ByteEqual.RISCV64.LinuxBoundary (view p child) child (calleeCode base)
      ⟨a, 32⟩ (inputLease initial ep) := by
    refine ⟨(frame.stable.1.registers .cur_privilege rfl).trans entry.platform.user, ?_, ?_, ?_, ?_, status, ?_, ?_, ?_⟩
    · intro s safe
      exact entry.platform.profile s (still safe)
    · intro s safe addr width form span _
      rw [← sameView safe]
      exact (entry.platform.fetchRam s (still safe) addr width form (.inr span)).ordinary
    · intro s safe addr input
      rw [← sameView safe]
      exact (entry.platform.bytesRam s (still safe) addr (loans input)).ordinary
    · intro s safe addr input
      exact entry.platform.readAddress s (still safe) addr (.inl (.inr (loans input)))
    · intro s safe
      obtain ⟨_, mode, _, _, proof⟩ := entry.platform.dataProfile s (still safe)
      exact ⟨mode, proof⟩
    · intro addr hit
      exact entry.platform.execGrant addr (.inr hit)
    · intro addr hit
      exact entry.platform.readGrant addr (.inl (.inr (loans hit)))
  refine ⟨?_, start.symm ▸ calleeAligned, start.symm ▸ pc, aEq.symm ▸ left, bEq.symm ▸ right,
    nEq.symm ▸ size, linkEq.symm ▸ back, leftExtent.symm ▸ field_valid entry present ep,
    rightExtent.symm ▸ (by cases ep; exact entry.needleValid; exact entry.endpointValid), ⟨_, sp, stackAligned⟩,
    linkEq.symm ▸ resumeAligned, linkEq.symm ▸ entry.platform.execGrant _ (.inl callerResume), ?_⟩
  · rw [start, leftExtent, rightExtent]
    refine ⟨boundary, ?_, entry.calleeValid, by omega⟩
    intro i within
    have h := Discv5.Model.ByteEqual.RISCV64.region_contains_offset _ entry.calleeValid i
      (show i < (calleeCode base).size by change i < 34 at within; change i < 36; omega)
    exact (code_unchanged entry frame (.inr h)).trans (entry.calleeLoaded i within)
  · rw [start, linkEq]
    intro site member eq
    exact entry.codeApart _ (eq ▸ child_pc_span entry member) callerResume

def entered (s : Machine) (base : Address) (ep : Bool) : Machine :=
  put (put (put (prepared base (compareSite ep) s) .nextPC (target base)) .x1 (resume base ep)) .PC (target base)

theorem invoke_compare {p : Placement} {initial s : Machine} {base : Address}
    (callee : CheckedCompare) (entry : Entry p initial base) (ep : Bool) (c : Cursor p initial base (compareSite ep) s)
    (index : Nat) (present : index < slotCount)
    (left : s.regs.get? .x10 = some (slotAddress (table p initial) index + fieldOffset ep))
    (right : s.regs.get? .x11 = some (peer initial ep)) (size : s.regs.get? .x12 = some 32#64) :
    ∃ t, Replay base (link initial) s
      (event base (compareSite ep) :: compareEvents base (slotAddress (table p initial) index + fieldOffset ep) (peer initial ep)) t ∧
      Cursor p initial base (afterCompare ep) t ∧
      t.regs.get? .x10 = some (Discv5.Reference.byteEqual (slotBytes p initial index ep) (inputBytes p initial ep) 32) ∧
      t.regs.get? .x9 = s.regs.get? .x9 ∧ t.regs.get? .x18 = s.regs.get? .x18 ∧ t.regs.get? .x19 = s.regs.get? .x19 ∧
      t.regs.get? .x20 = s.regs.get? .x20 ∧ t.regs.get? .x21 = s.regs.get? .x21 ∧
      t.regs.get? .x22 = s.regs.get? .x22 ∧ t.regs.get? .x23 = s.regs.get? .x23 ∧ t.mem = s.mem := by
  let child := entered s base ep
  let u := prepared base (compareSite ep) s
  let a := slotAddress (table p initial) index + fieldOffset ep
  let b := peer initial ep
  have frameU : Frame p initial u :=
    c.frame.put .nextPC (sitePC base (compareSite ep) + BitVec.ofNat 64 (siteAt (compareSite ep)).encoding.width) (by decide)
  have childFrame : Frame p initial child :=
    (((frameU.put .nextPC (target base) rfl).put .x1 (resume base ep) rfl).put .PC (target base) rfl)
  have jump : sitePC base (compareSite ep) + (displacement ep).signExtend 64 = target base := by
    cases ep
    · change base + 94#64 + (-6334#64) = base - 6240#64
      rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]
      rfl
    · change base + 110#64 + (-6350#64) = base - 6240#64
      rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]
      rfl
  have resumes : sitePC base (compareSite ep) + 4#64 = resume base ep := by
    cases ep
    · change base + 94#64 + 4#64 = base + 98#64
      rw [BitVec.add_assoc]
      rfl
    · change base + 110#64 + 4#64 = base + 114#64
      rw [BitVec.add_assoc]
      rfl
  have aligned : Sail.BitVec.access (target base) 0 = 0#1 := by
    apply halfword_aligned_of_toNat
    change (base - 6240#64).toNat % 2 = 0
    rw [BitVec.toNat_sub_of_le entry.calleeBelow, show (6240#64).toNat = 6240 from rfl]
    have lo := entry.calleeBelow
    have align := entry.alignment
    omega
  have atPC : u.regs.get? .PC = some (sitePC base (compareSite ep)) := (read_put_other _ _ _ _ (by decide)).trans c.pc
  have atNext : u.regs.get? .nextPC = some (resume base ep) := by
    have width : (siteAt (compareSite ep)).encoding.width = 4 := by cases ep <;> rfl
    unfold u prepared
    rw [width]
    change (put s .nextPC (sitePC base (compareSite ep) + 4#64)).regs.get? .nextPC = some (resume base ep)
    rw [resumes, read_put]
  have native := jump_link (s := u) (displacement ep) _ _ atPC atNext (jump.symm ▸ aligned)
    (entry.platform.profile u frameU.stable).1
  rw [jump] at native
  have op : (siteAt (compareSite ep)).scalar = .JAL (displacement ep, .Regidx 1) := by cases ep <;> rfl
  have obs : effectiveAddress s (siteAt (compareSite ep)) = 0 := by cases ep <;> rfl
  have first : BodyReplay base (link initial) s [event base (compareSite ep)] child :=
    by
      have one := retire_at entry c.frame (site_mem (compareSite ep)) c.pc
        (by rw [op]; exact native) ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
      simpa only [observed, event, obs] using one
  have pC : child.regs.get? .PC = some (target base) := read_put _ _ _
  have sp : child.regs.get? .x2 = some (stack initial).base := by
    simp (config := {decide := true}) only [child, entered, prepared, read_put_other, c.stack]
  have l : child.regs.get? .x10 = some a := by
    simp (config := {decide := true}) only [child, entered, prepared, read_put_other, left, a]
  have r : child.regs.get? .x11 = some b := by
    simp (config := {decide := true}) only [child, entered, prepared, read_put_other, right, b]
  have n : child.regs.get? .x12 = some 32#64 := by
    simp (config := {decide := true}) only [child, entered, prepared, read_put_other, size]
  have linkR : child.regs.get? .x1 = some (resume base ep) := by
    simp (config := {decide := true}) only [child, entered, read_put_other, read_put]
  have checked := actualChildEntry entry childFrame ep index present pC sp l r n linkR
  have childBase : Discv5.Model.ByteEqual.RISCV64.pc child = target base := by
    change (child.regs.get? .PC).getD 0 = _
    rw [pC]
    rfl
  have childLink : Discv5.Model.ByteEqual.RISCV64.link child = resume base ep := by
    change (child.regs.get? .x1).getD 0 = _
    rw [linkR]
    rfl
  have childLeft : Discv5.Model.ByteEqual.RISCV64.left child = a := by
    change (child.regs.get? .x10).getD 0 = _
    rw [l]
    rfl
  have childRight : Discv5.Model.ByteEqual.RISCV64.right child = b := by
    change (child.regs.get? .x11).getD 0 = _
    rw [r]
    rfl
  have childSize : Discv5.Requirements.ByteEqual.RISCV64.count child = 32 := by
    change ((child.regs.get? .x12).getD 0).toNat = _
    rw [n]
    rfl
  have env := checked.environment
  rw [childBase] at env
  have even := checked.returnAligned
  rw [childLink] at even
  have readable : Discv5.Model.ByteEqual.RISCV64.readableTail a b (32#64).toNat
      (Discv5.Requirements.ByteEqual.RISCV64.leftExtent child)
      (Discv5.Requirements.ByteEqual.RISCV64.rightExtent child) := by
    intro i within
    constructor
    · left
      rw [← childLeft]
      exact Discv5.Model.ByteEqual.RISCV64.region_contains_offset _ checked.leftValid i (by
        change i < Discv5.Requirements.ByteEqual.RISCV64.count child; rw [childSize]; exact within)
    · right
      rw [← childRight]
      exact Discv5.Model.ByteEqual.RISCV64.region_contains_offset _ checked.rightValid i (by
        change i < Discv5.Requirements.ByteEqual.RISCV64.count child; rw [childSize]; exact within)
  obtain ⟨last, nativeTail, _, returned, _⟩ :=
    Discv5.Model.ByteEqual.RISCV64.replay_call env pC a b 32 (resume base ep) l r n linkR even readable
  let trace := Discv5.Model.ByteEqual.RISCV64.callTrace (target base) a b 32
  have compared : Discv5.Requirements.ByteEqual.RISCV64.Completed child last trace := by
    unfold Discv5.Requirements.ByteEqual.RISCV64.Completed
    rw [childBase, childLink]
    exact ⟨nativeTail.raw, returned⟩
  obtain ⟨_, keeps⟩ := callee.abi (view p child) child last trace checked compared
  have result := callee.reference (view p child) child last trace checked compared
  have output : last.regs.get? .x10 =
      some (Discv5.Reference.byteEqual (slotBytes p initial index ep) (inputBytes p initial ep) 32) := by
    unfold Discv5.Requirements.ByteEqual.RISCV64.referenceResult at result
    rw [childLeft, childRight, childSize] at result
    apply result.trans
    apply congrArg (some : Address → Option Address)
    apply congrArg (fun (bit : Bool) => if bit then 1 else 0)
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    apply forall_congr'
    intro j
    apply imp_congr_right
    intro inRange
    have jMem : j < 32 := List.mem_range.mp inRange
    simp only []
    have fieldNoSent (k : Nat) (valid : k < slotCount) :
        ¬ (sentLoan p initial k).Contains (a + BitVec.ofNat 64 j) := by
      cases ep
      · unfold a
        simp only [fieldOffset, Bool.false_eq_true, if_false, BitVec.add_zero]
        exact sent_avoids_fields entry valid present (by omega)
      · unfold a
        change ¬ (sentLoan p initial k).Contains
          (slotAddress (table p initial) index + BitVec.ofNat 64 32 + BitVec.ofNat 64 j)
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact sent_avoids_fields entry valid present (by omega)
    have lByte : (view p child).byteAt (a + BitVec.ofNat 64 j) = slotBytes p initial index ep j := by
      have h := childFrame.data entry (.inr (.inl (field_bytes entry present ep jMem))) fieldNoSent
      cases ep <;> exact h
    have rByte : (view p child).byteAt (b + BitVec.ofNat 64 j) = inputBytes p initial ep j := by
      have clear (i : Nat) (valid : i < slotCount) : ¬ (sentLoan p initial i).Contains (b + BitVec.ofNat 64 j) := by
        intro h
        have apart := entry.platform.sentQueryApart i valid _ h
        cases ep
        · exact apart.1 (Discv5.Model.ByteEqual.RISCV64.region_contains_offset _ entry.needleValid j jMem)
        · exact apart.2.1 (Discv5.Model.ByteEqual.RISCV64.region_contains_offset _ entry.endpointValid j jMem)
      have h := childFrame.data entry (.inr (input_bytes entry ep jMem)) clear
      cases ep <;> exact h
    change ((view p child).byteAt (a + BitVec.ofNat 64 j) == (view p child).byteAt (b + BitVec.ofNat 64 j)) = true ↔ _
    rw [lByte, rByte]
  refine ⟨last, first.raw.append (inline_compare entry nativeTail.raw), ⟨child_frame childFrame keeps, (resume_site base ep) ▸ returned,
    (keeps.registers .x2 rfl).trans sp, ?_⟩, output, ?_, ?_, ?_, ?_, ?_, ?_, ?_, keeps.memory⟩
  · intro i hi
    unfold view
    rw [keeps.memory]
    exact c.memory i hi
  · exact (keeps.registers .x9 rfl).trans (by
      simp (config := {decide := true}) only [child, entered, prepared, read_put_other])
  · exact (keeps.registers .x18 rfl).trans (by
      simp (config := {decide := true}) only [child, entered, prepared, read_put_other])
  · exact (keeps.registers .x19 rfl).trans (by
      simp (config := {decide := true}) only [child, entered, prepared, read_put_other])
  · exact (keeps.registers .x20 rfl).trans (by
      simp (config := {decide := true}) only [child, entered, prepared, read_put_other])
  · exact (keeps.registers .x21 rfl).trans (by
      simp (config := {decide := true}) only [child, entered, prepared, read_put_other])
  · exact (keeps.registers .x22 rfl).trans (by
      simp (config := {decide := true}) only [child, entered, prepared, read_put_other])
  · exact (keeps.registers .x23 rfl).trans (by
      simp (config := {decide := true}) only [child, entered, prepared, read_put_other])

end Discv5.ChallengeFind.RISCV64
