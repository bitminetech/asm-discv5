import Proofs.Discv5OwnedKeyRISCV64Prepare
import Proofs.Discv5OwnedKeyRISCV64Loans
import Proofs.Discv5ByteEqualRISCV64Replay

namespace Discv5.OwnedKey.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view jump_link)

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000
set_option linter.unusedSimpArgs false

def callSite : Fin 48 := 27
def resumeSite : Fin 48 := 28
def callDelta : BitVec 21 := -15796

theorem call_encoding : (siteAt callSite).scalar = .JAL (callDelta, .Regidx 1) := rfl
theorem call_width : (siteAt callSite).encoding.width = 4 := rfl
theorem resume_site (base : Address) : resume base = sitePC base resumeSite := rfl

abbrev CheckedCompare := Discv5.Requirements.ByteEqual.RISCV64.Expected

def compareEvents (base a b : Address) (n : Nat) : List Access :=
  (Discv5.Model.ByteEqual.RISCV64.callTrace (target base) a b n).map childAccess

private theorem child_stable {p : Placement} {s t u : Machine} (frame : Frame p s t)
    (keeps : Discv5.Model.ByteEqual.RISCV64.Preserves t u) : Stable p s u := by
  have saved : Kept t u := by
    refine ⟨?_, keeps.tags, keeps.output, keeps.counter, keeps.choice⟩
    intro r fixed
    apply keeps.registers
    cases r <;> simp_all only [volatile, Discv5.Model.ByteEqual.RISCV64.writable, Bool.true_eq_false]
  exact ⟨frame.stable.1.trans saved, frame.stable.2.trans (.same keeps.memory)⟩

open Discv5.Model.ByteEqual.RISCV64 Discv5.Requirements.ByteEqual.RISCV64 in
private theorem child_frame {p : Placement} {s t u : Machine} (frame : Frame p s t)
    (keeps : Discv5.Model.ByteEqual.RISCV64.Preserves t u)
    {trace : List Observation} (entry : Discv5.Requirements.ByteEqual.RISCV64.Entry (view p t) t)
    (done : Discv5.Requirements.ByteEqual.RISCV64.Completed t u trace) : Frame p s u := by
  refine ⟨child_stable frame keeps, ?_, ?_⟩
  · intro addr outside
    rw [keeps.memory]
    exact frame.outside addr outside
  have readable : readableTail (left t) (right t) (remaining t).toNat (leftExtent t) (rightExtent t) := by
    intro i inside
    exact ⟨.inl (region_contains_offset (leftExtent t) entry.leftValid i inside),
      .inr (region_contains_offset (rightExtent t) entry.rightValid i inside)⟩
  obtain ⟨_, run, _, returned, _⟩ := replay_call entry.environment entry.atPC (left t) (right t)
    (remaining t) (Discv5.Model.ByteEqual.RISCV64.link t)
    entry.leftRegister entry.rightRegister entry.countRegister entry.returnRegister entry.returnAligned readable
  obtain ⟨_, _, unique⟩ := run.match_prefix entry.returnOutside returned done.1
  obtain ⟨_, rfl⟩ := unique done.2
  exact fun r h => run.present r (frame.present r h)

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
    (entry : Entry p initial base) (frame : Frame p initial child) (i : Candidate) (length : keyLength initial = BitVec.ofNat 64 (count i))
    (pc : child.regs.get? .PC = some (target base)) (sp : child.regs.get? .x2 = some (stack initial).base)
    (left : child.regs.get? .x10 = some (key initial))
    (right : child.regs.get? .x11 = some (nameAddress base i)) (size : child.regs.get? .x12 = some (BitVec.ofNat 64 (count i)))
    (back : child.regs.get? .x1 = some (resume base)) :
    Discv5.Requirements.ByteEqual.RISCV64.Entry (view p child) child := by
  let a := key initial
  have start : Discv5.Model.ByteEqual.RISCV64.pc child = target base := by
    change (child.regs.get? .PC).getD 0 = _
    rw [pc]
    rfl
  have aEq : Discv5.Model.ByteEqual.RISCV64.left child = a := by
    change (child.regs.get? .x10).getD 0 = _
    rw [left]
    rfl
  have bEq : Discv5.Model.ByteEqual.RISCV64.right child = nameAddress base i := by
    change (child.regs.get? .x11).getD 0 = _
    rw [right]
    rfl
  have nEq : Discv5.Model.ByteEqual.RISCV64.remaining child = BitVec.ofNat 64 (count i) := by
    change (child.regs.get? .x12).getD 0 = _
    rw [size]
    rfl
  have linkEq : Discv5.Model.ByteEqual.RISCV64.link child = resume base := by
    change (child.regs.get? .x1).getD 0 = _
    rw [back]
    rfl
  have leftExtent : Discv5.Requirements.ByteEqual.RISCV64.leftExtent child = ⟨a, count i⟩ := by
    unfold Discv5.Requirements.ByteEqual.RISCV64.leftExtent Discv5.Requirements.ByteEqual.RISCV64.count
    rw [aEq, nEq, count_nat]
  let queryLoan : Region := ⟨nameAddress base i, count i⟩
  have rightExtent : Discv5.Requirements.ByteEqual.RISCV64.rightExtent child = queryLoan := by
    unfold Discv5.Requirements.ByteEqual.RISCV64.rightExtent Discv5.Requirements.ByteEqual.RISCV64.count
    rw [bEq, nEq, count_nat]
  have rightValid : queryLoan.Valid := name_extent entry i
  have leftLoan : (Region.mk a (count i)) = input initial := by
    change Region.mk (key initial) (count i) = Region.mk (key initial) (input initial).size
    rw [input_size length]
  have calleeAligned : (target base).toNat % 4 = 0 := by
    change (base - 15728#64).toNat % 4 = 0
    rw [BitVec.toNat_sub_of_le entry.calleeBelow, show (15728#64).toNat = 15728 from rfl]
    have low := entry.calleeBelow
    have align := entry.alignment
    omega
  have callerResume : (callerCode base).Contains (resume base) :=
    Discv5.Model.ByteEqual.RISCV64.region_contains_offset _ entry.callerValid 72 (by change 72 < 116; decide)
  have resumeAligned : Sail.BitVec.access (resume base) 0 = 0#1 := by
    rw [resume_site]
    exact site_aligned entry resumeSite
  have stackAligned : (stack initial).base.toNat % 16 = 0 := by
    change (stackPointer initial - 112#64).toNat % 16 = 0
    rw [BitVec.toNat_sub_of_le entry.stackLower, show (112#64).toNat = 112 from rfl]
    have low := entry.stackLower
    have align := entry.stackAligned
    omega
  have loans {addr : Address} (read : (Region.mk a (count i)).Contains addr ∨ (queryLoan).Contains addr) :
      InputData initial base addr := by
    rcases read with l | r
    · exact .inl (leftLoan ▸ l)
    · obtain ⟨k, hk, eq⟩ := point_offset r
      exact .inr (.inr (eq ▸ name_point entry i k hk))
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
      ⟨a, count i⟩ (queryLoan) := by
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
      exact entry.platform.readAddress s (still safe) addr (.inl (loans input))
    · intro s safe
      obtain ⟨_, mode, _, _, proof⟩ := entry.platform.dataProfile s (still safe)
      exact ⟨mode, proof⟩
    · intro addr hit
      exact entry.platform.execGrant addr (.inr hit)
    · intro addr hit
      exact entry.platform.readGrant addr (.inl (loans hit))
  refine ⟨?_, start.symm ▸ calleeAligned, start.symm ▸ pc, aEq.symm ▸ left, bEq.symm ▸ right,
    nEq.symm ▸ size, linkEq.symm ▸ back, leftExtent.symm ▸ leftLoan.symm ▸ entry.inputValid,
    rightExtent.symm ▸ rightValid, ⟨_, sp, stackAligned⟩,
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
  put (put (put (prepared base callSite s) .nextPC (target base)) .x1 (resume base)) .PC (target base)

theorem invoke_compare {p : Placement} {initial s : Machine} {base : Address}
    (callee : CheckedCompare) (entry : Entry p initial base) (c : Cursor p initial base callSite s)
    (i : Candidate) (length : keyLength initial = BitVec.ofNat 64 (count i))
    (left : s.regs.get? .x10 = some (key initial))
    (right : s.regs.get? .x11 = some (nameAddress base i)) (size : s.regs.get? .x12 = some (BitVec.ofNat 64 (count i))) :
    ∃ t, Replay base (link initial) s
      (event base callSite :: compareEvents base (key initial) (nameAddress base i) (count i)) t ∧
      Cursor p initial base resumeSite t ∧
      t.regs.get? .x10 = some (Discv5.Reference.byteEqual (keyByte p initial) (fun k => (tableKey i)[k]!) (count i)) ∧
      ∀ r : Register, Discv5.Model.ByteEqual.RISCV64.writable r = false → r ≠ .x1 → t.regs.get? r = s.regs.get? r := by
  let child := entered s base
  let u := prepared base callSite s
  let a := key initial
  let b := nameAddress base i
  have frameU : Frame p initial u :=
    c.frame.put .nextPC (sitePC base callSite + BitVec.ofNat 64 (siteAt callSite).encoding.width) (by decide)
  have childFrame : Frame p initial child :=
    (((frameU.put .nextPC (target base) rfl).put .x1 (resume base) rfl).put .PC (target base) rfl)
  have jump : sitePC base callSite + callDelta.signExtend 64 = target base := by
    change base + 68#64 + (-15796#64) = base - 15728#64
    rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rfl
  have resumes : sitePC base callSite + 4#64 = resume base := by
    change base + 68#64 + 4#64 = base + 72#64
    rw [BitVec.add_assoc]
    rfl
  have aligned : Sail.BitVec.access (target base) 0 = 0#1 := by
    apply halfword_aligned_of_toNat
    change (base - 15728#64).toNat % 2 = 0
    rw [BitVec.toNat_sub_of_le entry.calleeBelow, show (15728#64).toNat = 15728 from rfl]
    have lo := entry.calleeBelow
    have align := entry.alignment
    omega
  have atPC : u.regs.get? .PC = some (sitePC base callSite) := (read_put_other _ _ _ _ (by decide)).trans c.pc
  have atNext : u.regs.get? .nextPC = some (resume base) := by
    unfold u prepared
    rw [call_width, show BitVec.ofNat 64 4 = 4#64 from rfl, resumes, read_put]
  have native := jump_link (s := u) callDelta _ _ atPC atNext (jump.symm ▸ aligned)
    (entry.platform.profile u frameU.stable).1
  rw [jump] at native
  have step : (executeScalar (siteAt callSite).scalar).run u =
      .ok (.Retire_Success ()) (put (put u .nextPC (target base)) .x1 (resume base)) := by
    rw [call_encoding]
    exact native
  have first : BodyReplay base (link initial) s [event base callSite] child := by
    have run := retire_at entry c.frame (site_mem callSite) c.pc step
      ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
    have obs : observed s (base + BitVec.ofNat 64 (siteAt callSite).offset) (siteAt callSite) =
        event base callSite := rfl
    rwa [obs] at run
  have pC : child.regs.get? .PC = some (target base) := read_put _ _ _
  have sp : child.regs.get? .x2 = some (stack initial).base := by
    simp (config := {decide := true}) only [child, entered, prepared, read_put_other, c.stack]
  have l : child.regs.get? .x10 = some a := by
    simp (config := {decide := true}) only [child, entered, prepared, read_put_other, left, a]
  have r : child.regs.get? .x11 = some b := by
    simp (config := {decide := true}) only [child, entered, prepared, read_put_other, right, b]
  have n : child.regs.get? .x12 = some (BitVec.ofNat 64 (count i)) := by
    simp (config := {decide := true}) only [child, entered, prepared, read_put_other, size]
  have linkR : child.regs.get? .x1 = some (resume base) := by
    simp (config := {decide := true}) only [child, entered, read_put_other, read_put]
  have checked := actualChildEntry entry childFrame i length pC sp l r n linkR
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
  have childSize : Discv5.Requirements.ByteEqual.RISCV64.count child = count i := by
    change ((child.regs.get? .x12).getD 0).toNat = _
    rw [n]
    exact count_nat i
  have env := checked.environment
  rw [childBase] at env
  have even := checked.returnAligned
  rw [childLink] at even
  have readable : Discv5.Model.ByteEqual.RISCV64.readableTail a b (BitVec.ofNat 64 (count i)).toNat
      (Discv5.Requirements.ByteEqual.RISCV64.leftExtent child)
      (Discv5.Requirements.ByteEqual.RISCV64.rightExtent child) := by
    intro k within
    constructor
    · left
      rw [← childLeft]
      exact Discv5.Model.ByteEqual.RISCV64.region_contains_offset _ checked.leftValid k (by
        change k < Discv5.Requirements.ByteEqual.RISCV64.count child; rw [childSize]; exact count_nat i ▸ within)
    · right
      rw [← childRight]
      exact Discv5.Model.ByteEqual.RISCV64.region_contains_offset _ checked.rightValid k (by
        change k < Discv5.Requirements.ByteEqual.RISCV64.count child; rw [childSize]; exact count_nat i ▸ within)
  obtain ⟨last, nativeTail, _, returned, _⟩ :=
    Discv5.Model.ByteEqual.RISCV64.replay_call env pC a b (BitVec.ofNat 64 (count i)) (resume base) l r n linkR even readable
  have tail := nativeTail.raw
  rw [count_nat i] at tail
  let trace := Discv5.Model.ByteEqual.RISCV64.callTrace (target base) a b (count i)
  have compared : Discv5.Requirements.ByteEqual.RISCV64.Completed child last trace := by
    unfold Discv5.Requirements.ByteEqual.RISCV64.Completed
    rw [childBase, childLink]
    exact ⟨tail, returned⟩
  obtain ⟨_, keeps⟩ := callee.abi (view p child) child last trace checked compared
  have result := callee.reference (view p child) child last trace checked compared
  have output : last.regs.get? .x10 =
      some (Discv5.Reference.byteEqual (keyByte p initial) (fun k => (tableKey i)[k]!) (count i)) := by
    unfold Discv5.Requirements.ByteEqual.RISCV64.referenceResult at result
    rw [childLeft, childRight, childSize] at result
    apply result.trans
    apply congrArg some
    apply congrArg (fun bit : Bool => if bit then 1 else 0)
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    apply forall_congr'
    intro j
    apply imp_congr_right
    intro inRange
    have jMem : j < count i := List.mem_range.mp inRange
    change ((view p child).byteAt (a + BitVec.ofNat 64 j) == (view p child).byteAt (b + BitVec.ofNat 64 j)) = true ↔ _
    rw [childFrame.keyByte entry i length j jMem, childFrame.nameByte entry i j jMem]
  refine ⟨last, first.raw.append (inline_compare entry tail), ⟨child_frame childFrame keeps checked compared,
    returned.trans (congrArg some (resume_site base)),
    (keeps.registers .x2 rfl).trans sp, keeps.memory.trans c.memory⟩, output, ?_⟩
  intro r held noLink
  exact (keeps.registers r held).trans (by
    have noPc : r ≠ .PC := by intro eq; subst r; contradiction
    have noNext : r ≠ .nextPC := by intro eq; subst r; contradiction
    unfold child entered prepared
    rw [read_put_other _ _ _ _ noPc, read_put_other _ _ _ _ noLink, read_put_other _ _ _ _ noNext,
      read_put_other _ _ _ _ noNext])

end Discv5.OwnedKey.RISCV64
