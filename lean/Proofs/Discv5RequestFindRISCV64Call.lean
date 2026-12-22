import Proofs.Discv5RequestFindRISCV64Prepare
import Proofs.Discv5ByteEqualRISCV64Replay

namespace Discv5.RequestFind.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view jump_link)

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000
set_option linter.unusedSimpArgs false

abbrev CheckedCompare := Discv5.Requirements.ByteEqual.RISCV64.Expected

def compareEvents (base a b : Address) : List Access :=
  (Discv5.Model.ByteEqual.RISCV64.callTrace (target base) a b 12).map childAccess

private theorem child_stable {p : Placement} {s t u : Machine} (frame : Frame p s t)
    (keeps : Discv5.Model.ByteEqual.RISCV64.Preserves t u) : Stable p s u := by
  have saved : Kept t u := by
    refine ⟨?_, keeps.tags, keeps.output, keeps.counter, keeps.choice⟩
    intro r fixed
    apply keeps.registers
    cases r <;> simp_all only [volatile, Discv5.Model.ByteEqual.RISCV64.writable, Bool.true_eq_false]
  exact ⟨frame.stable.1.trans saved, frame.stable.2.trans (.same keeps.memory)⟩

private theorem child_frame {p : Placement} {s t u : Machine} (frame : Frame p s t)
    (keeps : Discv5.Model.ByteEqual.RISCV64.Preserves t u)
    (present : ∀ r, (t.regs.get? r).isSome = true → (u.regs.get? r).isSome = true) :
    Frame p s u := by
  refine ⟨child_stable frame keeps, ?_, fun r h => present r (frame.present r h)⟩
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

private theorem actualChildEntry {p : Placement} {initial child : Machine} {base : Address}
    (entry : Entry p initial base) (frame : Frame p initial child) (index : Nat) (present : index < slotCount)
    (pc : child.regs.get? .PC = some (target base)) (sp : child.regs.get? .x2 = some (stack initial).base)
    (left : child.regs.get? .x10 = some (slotAddress (table p initial) index + 112#64))
    (right : child.regs.get? .x11 = some (needle initial)) (size : child.regs.get? .x12 = some 12#64)
    (back : child.regs.get? .x1 = some (resume base)) :
    Discv5.Requirements.ByteEqual.RISCV64.Entry (view p child) child := by
  let a := slotAddress (table p initial) index + 112#64
  have start : Discv5.Model.ByteEqual.RISCV64.pc child = target base := by
    change (child.regs.get? .PC).getD 0 = _
    rw [pc]
    rfl
  have aEq : Discv5.Model.ByteEqual.RISCV64.left child = a := by
    change (child.regs.get? .x10).getD 0 = _
    rw [left]
    rfl
  have bEq : Discv5.Model.ByteEqual.RISCV64.right child = needle initial := by
    change (child.regs.get? .x11).getD 0 = _
    rw [right]
    rfl
  have nEq : Discv5.Model.ByteEqual.RISCV64.remaining child = 12#64 := by
    change (child.regs.get? .x12).getD 0 = _
    rw [size]
    rfl
  have linkEq : Discv5.Model.ByteEqual.RISCV64.link child = resume base := by
    change (child.regs.get? .x1).getD 0 = _
    rw [back]
    rfl
  have leftExtent : Discv5.Requirements.ByteEqual.RISCV64.leftExtent child = ⟨a, 12⟩ := by
    unfold Discv5.Requirements.ByteEqual.RISCV64.leftExtent Discv5.Requirements.ByteEqual.RISCV64.count
    rw [aEq, nEq]
    rfl
  have rightExtent : Discv5.Requirements.ByteEqual.RISCV64.rightExtent child = needleLoan initial := by
    unfold Discv5.Requirements.ByteEqual.RISCV64.rightExtent Discv5.Requirements.ByteEqual.RISCV64.count
    rw [bEq, nEq]
    rfl
  have calleeAligned : (target base).toNat % 4 = 0 := by
    change (base - 6448#64).toNat % 4 = 0
    rw [BitVec.toNat_sub_of_le entry.calleeBelow, show (6448#64).toNat = 6448 from rfl]
    have low := entry.calleeBelow
    have align := entry.alignment
    omega
  have callerResume : (callerCode base).Contains (resume base) := by
    have h := body_span entry.callerValid (off := 72) (width := 1) (by decide) 0 (by decide)
    simpa only [resume, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using h
  have resumeAligned : Sail.BitVec.access (resume base) 0 = 0#1 := by
    apply halfword_aligned_of_toNat
    have fit := entry.callerValid
    change base.toNat + 120 ≤ 2^64 at fit
    have align := entry.alignment
    change (base + 72#64).toNat % 2 = 0
    have small : base.toNat + 72 < 2^64 := by omega
    rw [BitVec.toNat_add, show (72#64).toNat = 72 from rfl, Nat.mod_eq_of_lt small]
    omega
  have stackAligned : (stack initial).base.toNat % 16 = 0 := by
    change (stackPointer initial - 112#64).toNat % 16 = 0
    rw [BitVec.toNat_sub_of_le entry.stackLower, show (112#64).toNat = 112 from rfl]
    have low := entry.stackLower
    have align := entry.stackAligned
    omega
  have loans {addr : Address} (read : (Region.mk a 12).Contains addr ∨ (needleLoan initial).Contains addr) :
      DataBytes p initial addr := by
    rcases read with l | r
    · obtain ⟨i, hi, eq⟩ := point_offset l
      exact .inl (eq ▸ table_span entry present (off := 112) (width := 12) (by decide) i hi)
    · exact .inr r
  have still {s : Machine} (safe : Discv5.Model.ByteEqual.RISCV64.Preserves child s) : Stable p initial s :=
    child_stable frame safe
  have sameView {s : Machine} (safe : Discv5.Model.ByteEqual.RISCV64.Preserves child s) :
      view p s = view p child := by
    unfold view
    rw [safe.memory]
  have status : ∃ ms, child.regs.get? .mstatus = some ms ∧ _get_Mstatus_MPRV ms = 0#1 := by
    obtain ⟨ms, _, value, mprv, _⟩ := entry.platform.dataProfile child frame.stable
    exact ⟨ms, value, mprv⟩
  have boundary : Discv5.Model.ByteEqual.RISCV64.LinuxBoundary (view p child) child (calleeCode base)
      ⟨a, 12⟩ (needleLoan initial) := by
    refine ⟨(frame.stable.1.registers .cur_privilege rfl).trans entry.platform.user, ?_, ?_, ?_, ?_, status, ?_, ?_, ?_⟩
    · intro s safe
      exact entry.platform.profile s (still safe)
    · intro s safe addr width form span aligned
      rw [← sameView safe]
      exact (entry.platform.fetchRam s (still safe) addr width form (.inr span) aligned).ordinary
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
    nEq.symm ▸ size, linkEq.symm ▸ back, leftExtent.symm ▸ nonce_valid entry present,
    rightExtent.symm ▸ entry.needleValid, ⟨_, sp, stackAligned⟩,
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

def entered (s : Machine) (base : Address) : Machine :=
  put (put (put (prepared base 26 s) .nextPC (target base)) .x1 (resume base)) .PC (target base)

theorem invoke_compare {p : Placement} {initial s : Machine} {base : Address}
    (callee : CheckedCompare) (entry : Entry p initial base) (c : Cursor p initial base 26 s)
    (index : Nat) (present : index < slotCount)
    (left : s.regs.get? .x10 = some (slotAddress (table p initial) index + 112#64))
    (right : s.regs.get? .x11 = some (needle initial)) (size : s.regs.get? .x12 = some 12#64) :
    ∃ t, Replay base (link initial) s
      (event base 26 :: compareEvents base (slotAddress (table p initial) index + 112#64) (needle initial)) t ∧
      Cursor p initial base 27 t ∧
      t.regs.get? .x10 = some (Discv5.Reference.byteEqual (slotData p initial index).nonce (request p initial) 12) ∧
      t.regs.get? .x9 = s.regs.get? .x9 ∧ t.regs.get? .x18 = s.regs.get? .x18 ∧ t.regs.get? .x19 = s.regs.get? .x19 := by
  let child := entered s base
  let u := prepared base 26 s
  let a := slotAddress (table p initial) index + 112#64
  let b := needle initial
  have frameU : Frame p initial u :=
    c.frame.put .nextPC (sitePC base 26 + BitVec.ofNat 64 (siteAt 26).encoding.width) (by decide)
  have childFrame : Frame p initial child :=
    (((frameU.put .nextPC (target base) rfl).put .x1 (resume base) rfl).put .PC (target base) rfl)
  have jump : sitePC base 26 + (-6516 : BitVec 21).signExtend 64 = target base := by
    change base + 68#64 + (-6516#64) = base - 6448#64
    rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rfl
  have resumes : sitePC base 26 + 4#64 = resume base := by
    change base + 68#64 + 4#64 = base + 72#64
    rw [BitVec.add_assoc]
    rfl
  have aligned : Sail.BitVec.access (target base) 0 = 0#1 := by
    apply halfword_aligned_of_toNat
    change (base - 6448#64).toNat % 2 = 0
    rw [BitVec.toNat_sub_of_le entry.calleeBelow, show (6448#64).toNat = 6448 from rfl]
    have lo := entry.calleeBelow
    have align := entry.alignment
    omega
  have atPC : u.regs.get? .PC = some (sitePC base 26) := (read_put_other _ _ _ _ (by decide)).trans c.pc
  have atNext : u.regs.get? .nextPC = some (resume base) := by
    change (put s .nextPC (sitePC base 26 + 4#64)).regs.get? .nextPC = some (resume base)
    rw [resumes, read_put]
  have native := jump_link (s := u) (-6516) _ _ atPC atNext (jump.symm ▸ aligned)
    (entry.platform.profile u frameU.stable).1
  rw [jump] at native
  have first : BodyReplay base (link initial) s [event base 26] child :=
    retire_at entry c.frame (site_mem 26) c.pc native ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
  have pC : child.regs.get? .PC = some (target base) := read_put _ _ _
  have sp : child.regs.get? .x2 = some (stack initial).base := by
    simp (config := {decide := true}) only [child, entered, prepared, read_put_other, c.stack]
  have l : child.regs.get? .x10 = some a := by
    simp (config := {decide := true}) only [child, entered, prepared, read_put_other, left, a]
  have r : child.regs.get? .x11 = some b := by
    simp (config := {decide := true}) only [child, entered, prepared, read_put_other, right, b]
  have n : child.regs.get? .x12 = some 12#64 := by
    simp (config := {decide := true}) only [child, entered, prepared, read_put_other, size]
  have linkR : child.regs.get? .x1 = some (resume base) := by
    simp (config := {decide := true}) only [child, entered, read_put_other, read_put]
  have checked := actualChildEntry entry childFrame index present pC sp l r n linkR
  have childBase : Discv5.Model.ByteEqual.RISCV64.pc child = target base := by
    change (child.regs.get? .PC).getD 0 = _
    rw [pC]
    rfl
  have childLink : Discv5.Model.ByteEqual.RISCV64.link child = resume base := by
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
  have childSize : Discv5.Requirements.ByteEqual.RISCV64.count child = 12 := by
    change ((child.regs.get? .x12).getD 0).toNat = _
    rw [n]
    rfl
  have env := checked.environment
  rw [childBase] at env
  have even := checked.returnAligned
  rw [childLink] at even
  have readable : Discv5.Model.ByteEqual.RISCV64.readableTail a b (12#64).toNat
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
    Discv5.Model.ByteEqual.RISCV64.replay_call env pC a b 12 (resume base) l r n linkR even readable
  let trace := Discv5.Model.ByteEqual.RISCV64.callTrace (target base) a b 12
  have compared : Discv5.Requirements.ByteEqual.RISCV64.Completed child last trace := by
    unfold Discv5.Requirements.ByteEqual.RISCV64.Completed
    rw [childBase, childLink]
    exact ⟨nativeTail.raw, returned⟩
  obtain ⟨_, keeps⟩ := callee.abi (view p child) child last trace checked compared
  have result := callee.reference (view p child) child last trace checked compared
  have output : last.regs.get? .x10 =
      some (Discv5.Reference.byteEqual (slotData p initial index).nonce (request p initial) 12) := by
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
    have jMem : j < 12 := List.mem_range.mp inRange
    simp only []
    have lByte := childFrame.data entry
      (.inr (.inl (table_span entry present (off := 112) (width := 12) (by decide) j jMem)))
    have rByte := childFrame.data entry
      (.inr (.inr (Discv5.Model.ByteEqual.RISCV64.region_contains_offset _ entry.needleValid j jMem)))
    change ((view p child).byteAt (a + BitVec.ofNat 64 j) == (view p child).byteAt (b + BitVec.ofNat 64 j)) = true ↔ _
    change (view p child).byteAt (b + BitVec.ofNat 64 j) = (view p initial).byteAt (b + BitVec.ofNat 64 j) at rByte
    rw [lByte, rByte]
    rfl
  refine ⟨last, first.raw.append (inline_compare entry nativeTail.raw), ⟨child_frame childFrame keeps nativeTail.present, returned,
    (keeps.registers .x2 rfl).trans sp, keeps.memory.trans c.memory⟩, output, ?_, ?_, ?_⟩
  · exact (keeps.registers .x9 rfl).trans (by
      simp (config := {decide := true}) only [child, entered, prepared, read_put_other])
  · exact (keeps.registers .x18 rfl).trans (by
      simp (config := {decide := true}) only [child, entered, prepared, read_put_other])
  · exact (keeps.registers .x19 rfl).trans (by
      simp (config := {decide := true}) only [child, entered, prepared, read_put_other])

end Discv5.RequestFind.RISCV64
