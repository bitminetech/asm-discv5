import Proofs.Discv5OwnedKeyARM64Prepare
import Proofs.Discv5OwnedKeyARM64Call
import Proofs.Discv5IPLANARM64Run

namespace Discv5.OwnedKey.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt write_same write_other)
open Discv5.Model.Closer.ARM64 (compareFlags)

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def sameLength (s : State) (i : Candidate) : Bool := keyLength s == BitVec.ofNat 64 (count i)
def hit (s : State) (i : Candidate) : Bool := matchesKey (keyByte s) (keyLength s).toNat (tableKey i)

theorem hit_check (s : State) (i : Candidate) :
    hit s i = (sameLength s i &&
      (Discv5.Reference.byteEqual (keyByte s) (fun k => (tableKey i)[k]!) (count i) == 1)) := by
  unfold hit sameLength
  rw [matches_table]
  suffices len : (count i == (keyLength s).toNat) = (keyLength s == BitVec.ofNat 64 (count i)) by rw [len]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  exact ⟨fun eq => BitVec.eq_of_toNat_eq (eq.symm.trans (count_nat i).symm),
    fun eq => (count_nat i).symm.trans (congrArg BitVec.toNat eq).symm⟩

def probeTrace (s : State) (i : Candidate) : List Access :=
  [⟨sitePC s.pc 11, some (rowAddress s i.val + 1#64, 1), none⟩, event s.pc 12, event s.pc 13] ++
    if sameLength s i then
      [⟨sitePC s.pc 14, some (rowAddress s i.val, 1), none⟩,
       event s.pc 15, event s.pc 16, event s.pc 17, event s.pc 18, event s.pc 19] ++
       compareEvents s.pc (key s) (nameAddress s i) (count i) ++ [event s.pc 20]
    else []

private theorem flag_eq (left right : Address) : (compareFlags left right).z = (left == right) :=
  Discv5.IPLAN.ARM64.cmp64_eq _ _

private theorem branch_value (a b : Nat → BitVec 8) (n : Nat) :
    ((Discv5.Reference.byteEqual a b n == 0#64) != true) = (Discv5.Reference.byteEqual a b n == 1#64) := by
  unfold Discv5.Reference.byteEqual
  split <;> rfl

theorem probe {initial s : State} (callee : CheckedCompare) (entry : Entry initial) (i : Candidate) {remaining : Nat}
    (ready : LoopState initial s 11 i.val remaining) :
    ∃ t, Replay initial.pc (returnPC initial) s (probeTrace initial i) t ∧
      (if hit initial i then Cursor initial 25 t ∧ t.readReg64 .x0 = 1
       else LoopState initial t 21 i.val remaining) := by
  let row := rowAddress initial i.val
  have atLen : s.readReg64 (.gpr 21) + 1#64 = row + 1#64 := by rw [ready.row]
  have readLen : s.mem.canRead (row + 1#64) 1 = true := by
    rw [ready.cursor.mem]
    exact (metadata_byte entry i 1 (by decide)).1
  obtain ⟨load, c12⟩ := ready.cursor.loadByteAt (j := 12) entry 9 21 1 (row + 1#64)
    (by decide) (by decide) atLen readLen rfl rfl
  let u := writeAt s 9 ((s.mem.read8 (row + 1#64)).zeroExtend 64) (sitePC initial.pc 12)
  have at12 : Cursor initial 12 u := c12
  have len : u.readReg64 (.gpr 9) = BitVec.ofNat 64 (count i) := by
    unfold u
    rw [write_same _ _ _ _ (by decide), ready.cursor.mem, (metadata_byte entry i 1 (by decide)).2, count_word]
  obtain ⟨cmp, c13⟩ := at12.compareAt (j := 13) entry (.gpr 9) (.gpr 20) rfl rfl
  let v := (u.setPState (compareFlags (u.readReg64 (.gpr 9)) (u.readReg64 (.gpr 20)))).setPC (sitePC initial.pc 13)
  have at13 : Cursor initial 13 v := c13
  have compared : ConditionHolds .NE v.pstate = !sameLength initial i := by
    change (!(compareFlags (u.readReg64 (.gpr 9)) (u.readReg64 (.gpr 20))).z) = _
    rw [flag_eq, len]
    change (!(BitVec.ofNat 64 (count i) == s.readReg64 (.gpr 20))) = _
    rw [ready.length, BEq.comm]
    rfl
  cases lengths : sameLength initial i with
  | false =>
    obtain ⟨skip, c21⟩ := at13.condAt (j := 21) entry .NE 32 true rfl (by rw [compared, lengths]; rfl) rfl
    have no : hit initial i = false := by simp [hit_check, lengths]
    have path := load.append (cmp.append skip)
    refine ⟨v.setPC (sitePC initial.pc 21), ?_, ?_⟩
    · simpa only [probeTrace, row, lengths, if_false, List.append_nil] using path
    · simp only [no, Bool.false_eq_true, if_false]
      exact ⟨c21, ready.key, ready.length, ready.row, ready.count⟩
  | true =>
    have matchSize : keyLength initial = BitVec.ofNat 64 (count i) := beq_iff_eq.mp lengths
    obtain ⟨fall, c14⟩ := at13.condAt (j := 14) entry .NE 32 false rfl
      (by rw [compared, lengths]; rfl) rfl
    let a := v.setPC (sitePC initial.pc 14)
    have at14 : Cursor initial 14 a := c14
    have grant : a.mem.canRead row 1 = true := by
      rw [at14.mem]
      have read := (metadata_byte entry i 0 (by decide)).1
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using read
    have off : a.readReg64 (.gpr 21) + 0#64 = row := by
      change s.readReg64 (.gpr 21) + 0#64 = _
      rw [BitVec.add_zero, ready.row]
    obtain ⟨startLoad, c15⟩ := at14.loadByteAt (j := 15) entry 9 21 0 row
      (by decide) (by decide) off grant rfl rfl
    let b := writeAt a 9 ((a.mem.read8 row).zeroExtend 64) (sitePC initial.pc 15)
    have at15 : Cursor initial 15 b := c15
    obtain ⟨namesADR, c16⟩ := at15.adrAt (j := 16) entry 1 (-15820#64) (by decide) rfl rfl
    let c := writeAt b 1 (sitePC initial.pc 15 + (-15820#64)) (sitePC initial.pc 16)
    have at16 : Cursor initial 16 c := c16
    obtain ⟨nameAdd, c17⟩ := at16.addRegsAt (j := 17) entry 1 .x1 (.gpr 9) (by decide) rfl rfl
    obtain ⟨setKey, c18⟩ := c17.moveAt (j := 18) entry 0 19 (by decide) (by decide) rfl rfl
    obtain ⟨setLen, c19⟩ := c18.moveAt (j := 19) entry 2 20 (by decide) (by decide) rfl rfl
    let d := writeAt c 1 (c.readReg64 .x1 + c.readReg64 (.gpr 9)) (sitePC initial.pc 17)
    let e := writeAt d 0 (d.readReg64 (.gpr 19)) (sitePC initial.pc 18)
    let f := writeAt e 2 (e.readReg64 (.gpr 20)) (sitePC initial.pc 19)
    have at19 : Cursor initial 19 f := c19
    have nameBase : sitePC initial.pc 15 + (-15820#64) = (names initial).base := by
      rw [names_base, BitVec.sub_eq_add_neg]
      change initial.pc + 60#64 + (-15820#64) = _
      rw [BitVec.add_assoc]
      rfl
    have begin : c.readReg64 (.gpr 9) = BitVec.ofNat 64 (start i) := by
      unfold c b
      rw [write_other _ _ _ _ _ (by decide), write_same _ _ _ _ (by decide), at14.mem]
      have read := (metadata_byte entry i 0 (by decide)).2
      simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at read
      rw [read, start_word]
    have endName : f.readReg64 .x1 = nameAddress initial i := by
      change c.readReg64 .x1 + c.readReg64 (.gpr 9) = _
      rw [begin]
      change sitePC initial.pc 15 + (-15820#64) + BitVec.ofNat 64 (start i) = _
      rw [nameBase]
      rfl
    obtain ⟨g, call, c20, result, preserve⟩ := call_compare callee entry at19 i ready.key endName ready.length matchSize
    have outcome : ((g.readReg .W64 (.gpr 0) == 0#64) != true) = hit initial i := by
      change ((g.readReg64 .x0 == 0#64) != true) = _
      rw [result, branch_value, hit_check, lengths, Bool.true_and]
      rfl
    have dest : BitVec.ofNat 64 (4 * (20 : Site).val) + (if hit initial i then 20#64 else 4#64) =
        BitVec.ofNat 64 (4 * (if hit initial i then (25 : Site) else 21).val) := by
      cases hit initial i <;> rfl
    obtain ⟨checked, last⟩ := c20.cbnzAt entry .W64 0 20 (hit initial i) rfl outcome dest
    have path := load.append (cmp.append (fall.append (startLoad.append (namesADR.append
      (nameAdd.append (setKey.append (setLen.append (call.append checked))))))))
    refine ⟨g.setPC (sitePC initial.pc (if hit initial i then 25 else 21)), ?_, ?_⟩
    · simpa only [probeTrace, row, lengths, if_true, event, List.cons_append, List.nil_append,
        List.append_assoc] using path
    · cases found : hit initial i with
      | false =>
        simp only [found, Bool.false_eq_true, if_false] at last ⊢
        exact ⟨last, (preserve 19 (by decide) (by decide)).trans ready.key,
          (preserve 20 (by decide) (by decide)).trans ready.length,
          (preserve 21 (by decide) (by decide)).trans ready.row,
          (preserve 22 (by decide) (by decide)).trans ready.count⟩
      | true =>
        simp only [found, if_true] at last ⊢
        refine ⟨last, result.trans ?_⟩
        rw [hit_check, lengths, Bool.true_and] at found
        exact beq_iff_eq.mp found

end Discv5.OwnedKey.ARM64
