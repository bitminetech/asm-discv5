import Proofs.Discv5OwnedKeyX86_64Prepare
import Proofs.Discv5OwnedKeyX86_64Call

namespace Discv5.OwnedKey.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress)

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

def sameLength (s : Cpu) (i : Candidate) : Bool := keyLength s == BitVec.ofNat 64 (count i)
def hit (s : Cpu) (i : Candidate) : Bool := matchesKey (keyByte s) (keyLength s).toNat (tableKey i)

theorem hit_check (s : Cpu) (i : Candidate) :
    hit s i = (sameLength s i &&
      (Discv5.Reference.byteEqual (keyByte s) (fun k => (tableKey i)[k]!) (count i) == 1)) := by
  unfold hit sameLength
  rw [matches_table]
  suffices len : (count i == (keyLength s).toNat) = (keyLength s == BitVec.ofNat 64 (count i)) by rw [len]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  exact ⟨fun eq => BitVec.eq_of_toNat_eq (eq.symm.trans (count_nat i).symm),
    fun eq => (count_nat i).symm.trans (congrArg BitVec.toNat eq).symm⟩

def callEvent (s : Cpu) : Access := ⟨sitePC s.rip 19, 5, none, some (spillAddress s 8, 8)⟩

def probeTrace (s : Cpu) (i : Candidate) : List Access :=
  [readEvent s.rip 11 (rowAddress s i.val + 1#64) 1, event s.rip 12, event s.rip 13] ++
    if sameLength s i then
      [readEvent s.rip 14 (rowAddress s i.val) 1, event s.rip 15, event s.rip 16,
       event s.rip 17, event s.rip 18, callEvent s] ++
      compareEvents s.rip (key s) (nameAddress s i) (spillAddress s 8) (count i) ++
      [event s.rip 20, event s.rip 21]
    else []

private theorem branch_value (a b : Nat → BitVec 8) (n : Nat) :
    (!(Discv5.Reference.byteEqual a b n == 0#64)) = (Discv5.Reference.byteEqual a b n == 1#64) := by
  unfold Discv5.Reference.byteEqual
  split <;> rfl

theorem probe {auth : Authority} {initial s : Cpu} (callee : CheckedCompare) (entry : Entry auth initial)
    (i : Candidate) {remaining : Nat} (ready : LoopState initial s 11 i.val remaining) :
    ∃ t, Replay initial.rip (continuation initial) s (probeTrace initial i) t ∧
      (if hit initial i then Cursor initial 26 t ∧ t.regs.rax = 1 ∧ t.regs.rsp = spillAddress initial 7
       else LoopState initial t 22 i.val remaining) := by
  let row := rowAddress initial i.val
  obtain ⟨load, c12⟩ := ready.cursor.loadByteAt (j := 12) entry .rax .r12 1 6 rfl rfl
  let u := movePC s .rax ((s.mem.read (s.regs.r12 + 1#64)).zeroExtend 64) (sitePC initial.rip 12)
  have at12 : Cursor initial 12 u := c12
  have load' : Replay initial.rip (continuation initial) s [readEvent initial.rip 11 (row + 1#64) 1] u := by
    change Replay initial.rip (continuation initial) s [readEvent initial.rip 11 (s.regs.r12 + 1#64) 1] u at load
    rwa [ready.row] at load
  have value : u.regs.rax = BitVec.ofNat 64 (count i) := by
    change (s.mem.read (s.regs.r12 + 1#64)).zeroExtend 64 = _
    rw [ready.row, ready.cursor.frame.outside.lengthByte entry i 1 (by decide), count_word]
  obtain ⟨cmp, c13, tested⟩ := at12.cmpRegisters (j := 13) entry .rax .rbp 3 rfl rfl
  let v := compareQ u u.regs.rax u.regs.rbp (sitePC initial.rip 13)
  have at13 : Cursor initial 13 v := c13
  have equal : v.flags.zf = sameLength initial i := by
    change v.flags.zf = (u.regs.rax == u.regs.rbp) at tested
    rw [tested, value]
    change (BitVec.ofNat 64 (count i) == s.regs.rbp) = _
    rw [ready.length, BEq.comm]
    rfl
  cases lengths : sameLength initial i with
  | false =>
    obtain ⟨skip, c22⟩ := at13.branchAt (j := 22) entry .ne 31 true rfl (by
      change (!v.flags.zf) = true
      rw [equal, lengths]
      rfl) rfl
    have no : hit initial i = false := by simp [hit_check, lengths]
    have path := load'.append (cmp.append skip)
    refine ⟨{v with rip := sitePC initial.rip 22}, ?_, ?_⟩
    · simpa only [probeTrace, row, lengths, Bool.false_eq_true, if_false, List.append_nil] using path
    · simp only [no, Bool.false_eq_true, if_false]
      exact ⟨c22, ready.key, ready.length, ready.row, ready.count, ready.stack⟩
  | true =>
    have matchSize : keyLength initial = BitVec.ofNat 64 (count i) := beq_iff_eq.mp lengths
    obtain ⟨fall, c14⟩ := at13.branchAt (j := 14) entry .ne 31 false rfl (by
      change (!v.flags.zf) = false
      rw [equal, lengths]
      rfl) rfl
    let a := {v with rip := sitePC initial.rip 14}
    have at14 : Cursor initial 14 a := c14
    obtain ⟨offLoad, c15⟩ := at14.loadByteAt (j := 15) entry .rax .r12 0 5 rfl rfl
    let b := movePC a .rax ((a.mem.read (a.regs.r12 + 0#64)).zeroExtend 64) (sitePC initial.rip 15)
    have at15 : Cursor initial 15 b := c15
    have offLoad' : Replay initial.rip (continuation initial) a [readEvent initial.rip 14 row 1] b := by
      change Replay initial.rip (continuation initial) a [readEvent initial.rip 14 (s.regs.r12 + 0#64) 1] b at offLoad
      rwa [ready.row, BitVec.add_zero] at offLoad
    obtain ⟨namesLEA, c16⟩ := at15.ripLeaAt (j := 16) entry .rsi (-14712#64) rfl rfl
    let c := movePC b .rsi (sitePC initial.rip 16 + (-14712#64)) (sitePC initial.rip 16)
    have at16 : Cursor initial 16 c := c16
    obtain ⟨nameAdd, c17⟩ := at16.addRegistersAt (j := 17) entry .rsi .rax rfl rfl
    obtain ⟨setKey, c18⟩ := c17.moveAt (j := 18) entry .rdi .rbx 3 rfl rfl
    obtain ⟨setLen, c19⟩ := c18.moveAt (j := 19) entry .rdx .rbp 3 rfl rfl
    let d := addRegisters c .rsi .rax (sitePC initial.rip 17)
    let e := movePC d .rdi d.regs.rbx (sitePC initial.rip 18)
    let f := movePC e .rdx e.regs.rbp (sitePC initial.rip 19)
    have at19 : Cursor initial 19 f := c19
    have nameBase : sitePC initial.rip 16 + (-14712#64) = (names initial).base := by
      change initial.rip + 56#64 + (-14712#64) = initial.rip + (-14656#64)
      rw [BitVec.add_assoc]
      rfl
    have begin : c.regs.rax = BitVec.ofNat 64 (start i) := by
      change ((s.mem.read (s.regs.r12 + 0#64)).zeroExtend 64) = _
      rw [ready.row]
      have same := ready.cursor.frame.outside.lengthByte entry i 0 (by decide)
      simp only [Nat.add_zero] at same
      rw [same, start_word]
    have endName : f.regs.rsi = nameAddress initial i := by
      change (sitePC initial.rip 16 + (-14712#64)) + c.regs.rax = _
      rw [nameBase, begin]
      rfl
    obtain ⟨g, call, c20, stack, value, keep⟩ :=
      invoke_compare callee entry at19 i ready.stack ready.key endName ready.length matchSize
    obtain ⟨test, c21, evaluated⟩ := c20.testAt (j := 21) entry rfl rfl
    let h := testRax g (sitePC initial.rip 21)
    have at21 : Cursor initial 21 h := c21
    have outcome : (!h.flags.zf) = hit initial i := by
      rw [evaluated, value, branch_value, hit_check, lengths, Bool.true_and]
      rfl
    have dest : BitVec.ofNat 64 offsets[(21 : Site).val]! + 2#64 + (if hit initial i then 11#64 else 0#64) =
        BitVec.ofNat 64 offsets[(if hit initial i then (26 : Site) else 22).val]! := by
      cases hit initial i <;> rfl
    obtain ⟨checked, last⟩ := at21.branchAt entry .ne 11 (hit initial i) rfl outcome dest
    have path := load'.append (cmp.append (fall.append (offLoad'.append (namesLEA.append
      (nameAdd.append (setKey.append (setLen.append (call.append (test.append checked)))))))))
    refine ⟨{h with rip := sitePC initial.rip (if hit initial i then 26 else 22)}, ?_, ?_⟩
    · simpa only [probeTrace, row, lengths, if_true, event, callEvent, callSite,
        List.cons_append, List.nil_append, List.append_assoc] using path
    · cases found : hit initial i with
      | false =>
        simp only [found, Bool.false_eq_true, if_false] at last ⊢
        exact ⟨last, keep.1.trans ready.key, keep.2.1.trans ready.length,
          keep.2.2.1.trans ready.row, keep.2.2.2.1.trans ready.count, stack⟩
      | true =>
        simp only [found, if_true] at last ⊢
        refine ⟨last, value.trans ?_, stack⟩
        rw [hit_check, lengths, Bool.true_and] at found
        exact beq_iff_eq.mp found

end Discv5.OwnedKey.X86_64
