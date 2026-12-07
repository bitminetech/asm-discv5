import Proofs.Discv5MsgFieldARM64Step
import Proofs.Discv5MsgField

namespace Discv5.Model.MsgField.ARM64

open Arm64 Discv5.Baseline Discv5.Reference.MsgField
open Discv5.Model.Closer.ARM64 (compareFlags compare_carry)

set_option maxRecDepth 6000
set_option maxHeartbeats 1400000

def indexInput (s : State) : Address := s.readReg64 (.gpr 1)
def continuation (s : State) : Address := s.readReg64 (.gpr 30)

def noReads (base : Address) (sites : List (Fin 18)) : List Observation :=
  sites.map (fun site => (sitePC base site, none))

def startTrace (s : State) : List Observation :=
  noReads s.pc [0, 1] ++ [(sitePC s.pc 2, some (header s + 8#64, 8))] ++
    noReads s.pc [3] ++ [(sitePC s.pc 4, some (tableBase s + 24#64, 8))] ++ noReads s.pc [5]

def loopTrace (base table : Address) (i : Nat) : List Nat → Nat → List Observation
  | [], _ => noReads base [6, 7, 14, 15]
  | _ :: _, 0 => noReads base [6, 7, 8, 9, 16, 17]
  | width :: rest, k+1 => noReads base [6, 7, 8, 9, 10] ++
      [(sitePC base 11, some (recordAddress table i + 24#64, 8))] ++
      noReads base [12, 13] ++ loopTrace base table (i+width) rest k

structure LoopRegs (s : State) (table : Address) (total index k : Nat) : Prop where
  tableReg : s.readReg64 (.gpr 9) = table
  limit : s.readReg64 (.gpr 11) = BitVec.ofNat 64 total
  record : s.readReg64 (.gpr 10) = BitVec.ofNat 64 index
  wanted : s.readReg64 (.gpr 1) = BitVec.ofNat 64 k

set_option linter.unusedSimpArgs false in
theorem prologue {s : State} (start : Cursor s.pc 0 s) (total : Nat)
    (offsetRead : s.mem.canRead (header s + 8#64) 8 = true)
    (rootRead : s.mem.canRead (tableBase s + 24#64) 8 = true)
    (rootCount : subtreeCount s.mem (tableBase s) 0 = BitVec.ofNat 64 total) :
    ∃ t, FramedReplay s.pc s (startTrace s) t ∧ Cursor s.pc 6 t ∧
      LoopRegs t (tableBase s) total 1 (indexInput s).toNat := by
  let base := s.pc
  have h0 := site0 start
  let a := writeAt s 9 23776#64 (sitePC base 1)
  have aStart : Cursor base 1 a := h0.2
  have h1 := site1 aStart
  let b := writeAt a 9 (a.readReg64 (.gpr 0) + (a.readReg64 (.gpr 9) <<< 0)) (sitePC base 2)
  have bStart : Cursor base 2 b := h1.2
  have b9 : b.readReg64 (.gpr 9) = header s := by
    simp [b, a, write_read, header, itemsOffset]
  have bm : b.mem = s.mem := by simp only [b, a, write_mem]
  have allowed2 : b.mem.canRead (b.readReg64 (.gpr 9) + 8#64) 8 = true := by
    rw [b9, bm]
    exact offsetRead
  have h2 := site2 bStart allowed2
  let c := writeAt b 10 (relativeRecords s) (sitePC base 3)
  have h2' : FramedReplay base b [(sitePC base 2, some (header s + 8#64, 8))] c ∧ Cursor base 3 c := by
    simpa only [b9, bm] using h2
  have h3 := site3 h2'.2
  let d := writeAt c 9 (c.readReg64 (.gpr 9) + (c.readReg64 (.gpr 10) <<< 0)) (sitePC base 4)
  have dStart : Cursor base 4 d := h3.2
  have d9 : d.readReg64 (.gpr 9) = tableBase s := by
    simp [d, c, write_read, tableBase]
    exact b9
  have dm : d.mem = s.mem := by simp only [d, c, write_mem, bm]
  have allowed4 : d.mem.canRead (d.readReg64 (.gpr 9) + 24#64) 8 = true := by
    rw [d9, dm]
    exact rootRead
  have h4 := site4 dStart allowed4
  let e := writeAt d 11 (BitVec.ofNat 64 total) (sitePC base 5)
  have rootValue : s.mem.read64 (tableBase s + 24#64) = BitVec.ofNat 64 total := by
    simpa [subtreeCount, recordAddress] using rootCount
  have h4' : FramedReplay base d [(sitePC base 4, some (tableBase s + 24#64, 8))] e ∧ Cursor base 5 e := by
    simpa only [d9, dm, rootValue] using h4
  have h5 := site5 h4'.2
  refine ⟨_, h0.1.trans (h1.1.trans (h2'.1.trans (h3.1.trans (h4'.1.trans h5.1)))), h5.2, ?_⟩
  constructor <;> simp [e, d, c, b, a, write_read, indexInput, header, tableBase, itemsOffset]

set_option linter.unusedSimpArgs false in
/-- Every traversal advances in the finite preorder table. The requested
index is a full register value, so a very large request still exits at the
root limit without decrement wrap or scanning unused records. -/
theorem walk {base table : Address} {total : Nat} {memory : Memory}
    (spans : List Nat) (i k : Nat) (within : i + spans.sum = total)
    (bounded : total ≤ capacity) (indexBound : k < 2^64)
    (positive : ∀ n ∈ spans, 0 < n)
    (readable : ∀ j < total, memory.canRead (recordAddress table j + 24#64) 8 = true)
    (encoded : EncodedTail (subtreeCount memory table) i spans) {s : State}
    (start : Cursor base 6 s) (mem : s.mem = memory) (regs : LoopRegs s table total i k) :
    ∃ t, FramedReplay base s (loopTrace base table i spans k) t ∧
      t.pc = continuation s ∧
      t.readReg64 (.gpr 0) = ((select i spans k).map (recordAddress table)).getD 0 := by
  induction spans generalizing i k s with
  | nil =>
    have done : i = total := by simpa using within
    have h6 := site6 start
    let a := (s.setPState (compareFlags (s.readReg64 (.gpr 10)) (s.readReg64 (.gpr 11)))).setPC (sitePC base 7)
    have aStart : Cursor base 7 a := h6.2
    have carry : a.pstate.c = true := by
      change (compareFlags _ _).c = _
      rw [compare_carry, regs.record, regs.limit, done]
      simp
    have h7 := site7 aStart
    simp only [carry, if_true] at h7
    have h14 := site14 h7.2
    have h15 := site15 h14.2
    have run := h6.1.trans (h7.1.trans (h14.1.trans h15))
    simp only [List.cons_append, List.nil_append] at run
    rw [← show loopTrace base table i [] k =
      [(sitePC base 6, none), (sitePC base 7, none), (sitePC base 14, none), (sitePC base 15, none)] by
        simp [loopTrace, noReads]] at run
    refine ⟨_, run, ?_, ?_⟩
    · change (writeAt (a.setPC (sitePC base 14)) 0 0#64 (sitePC base 15)).readReg64 (.gpr 30) = _
      simp [a, continuation, pc_read, flags_read, write_read]
    · simp [select, a, pc_read, flags_read, write_read]
  | cons width tail ih =>
    have widthPositive := positive width List.mem_cons_self
    have inside : i < total := by simp only [List.sum_cons] at within; omega
    have totalSmall : total < 2^64 := by unfold capacity at bounded; omega
    have iSmall : i < 2^64 := by omega
    have h6 := site6 start
    let a := (s.setPState (compareFlags (s.readReg64 (.gpr 10)) (s.readReg64 (.gpr 11)))).setPC (sitePC base 7)
    have aStart : Cursor base 7 a := h6.2
    have carry : a.pstate.c = false := by
      change (compareFlags _ _).c = _
      rw [compare_carry, regs.record, regs.limit]
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt iSmall, Nat.mod_eq_of_lt totalSmall]
      exact decide_eq_false (by omega)
    have h7 := site7 aStart
    simp only [carry, Bool.false_eq_true, if_false] at h7
    let b := a.setPC (sitePC base 8)
    have bStart : Cursor base 8 b := h7.2
    have h8 := site8 bStart
    have actualAddr : b.readReg64 (.gpr 9) + (b.readReg64 (.gpr 10) <<< 5) =
        recordAddress table i := by
      simp only [b, a, pc_read, flags_read, regs.tableReg, regs.record]
      exact addr_exact table i
    let c := writeAt b 12 (recordAddress table i) (sitePC base 9)
    have h8' : FramedReplay base b [(sitePC base 8, none)] c ∧ Cursor base 9 c := by
      simpa only [actualAddr] using h8
    have wanted : c.readReg .W64 (.gpr 1) = BitVec.ofNat 64 k := by
      change c.readReg64 (.gpr 1) = _
      simp only [c, b, a, pc_read, flags_read, write_other _ 12 1 _ _ (by decide), regs.wanted]
    have h9 := site9 h8'.2
    cases k with
    | zero =>
      simp only [wanted, beq_self_eq_true, if_true] at h9
      have h16 := site16 h9.2
      have h17 := site17 h16.2
      refine ⟨_, h6.1.trans (h7.1.trans (h8'.1.trans (h9.1.trans (h16.1.trans h17)))), ?_, ?_⟩
      · change (writeAt (c.setPC (sitePC base 16)) 0 ((c.setPC (sitePC base 16)).readReg64 (.gpr 12)) (sitePC base 17)).readReg64 (.gpr 30) = _
        simp [a, b, c, continuation, pc_read, flags_read, write_read]
      · simp [select, c, pc_read, write_read]
    | succ k =>
      have kNonzero : BitVec.ofNat 64 (k + 1) ≠ (0 : Address) := by
        intro same
        have v := congrArg BitVec.toNat same
        have small : k + 1 < 2^64 := indexBound
        change (k + 1) % 2^64 = 0 at v
        rw [Nat.mod_eq_of_lt small] at v
        omega
      simp only [wanted, beq_iff_eq, kNonzero, if_false] at h9
      let d := c.setPC (sitePC base 10)
      have dStart : Cursor base 10 d := h9.2
      have h10 := site10 dStart
      let e := writeAt d 1 (BitVec.ofNat 64 k) (sitePC base 11)
      have dec : d.readReg64 (.gpr 1) - 1#64 = BitVec.ofNat 64 k :=
        (congrArg (fun n => n - 1#64) wanted).trans (dec_exact (k+1) (by omega))
      have h10' : FramedReplay base d [(sitePC base 10, none)] e ∧ Cursor base 11 e := by
        simpa only [dec] using h10
      have e12 : e.readReg64 (.gpr 12) = recordAddress table i := by
        simp [e, d, c, pc_read, write_read]
      have em : e.mem = memory := by
        change (writeAt d 1 (BitVec.ofNat 64 k) (sitePC base 11)).mem = _
        rw [write_mem]
        change c.mem = _
        simp only [c, write_mem]
        exact mem
      have h11 := site11 h10'.2 (by rw [e12, em]; exact readable i inside)
      let f := writeAt e 13 (BitVec.ofNat 64 width) (sitePC base 12)
      have h11' : FramedReplay base e [(sitePC base 11, some (recordAddress table i + 24#64, 8))] f ∧
          Cursor base 12 f := by
        have child : memory.read64 (recordAddress table i + 24#64) = BitVec.ofNat 64 width := encoded.1
        simpa only [e12, em, child] using h11
      have h12 := site12 h11'.2
      have sum : f.readReg64 (.gpr 10) + (f.readReg64 (.gpr 13) <<< 0) =
          BitVec.ofNat 64 (i+width) := by
        simp [f, e, d, c, b, a, pc_read, flags_read, write_read]
        rw [show s.readReg64 (.gpr 10#5) = _ from regs.record]
        exact advance_exact i width
      let g := writeAt f 10 (BitVec.ofNat 64 (i+width)) (sitePC base 13)
      have h12' : FramedReplay base f [(sitePC base 12, none)] g ∧ Cursor base 13 g := by
        simpa only [sum] using h12
      have h13 := site13 h12'.2
      let next := g.setPC (sitePC base 6)
      have step :=
        h6.1.trans (h7.1.trans (h8'.1.trans (h9.1.trans (h10'.1.trans (h11'.1.trans
          (h12'.1.trans h13.1))))))
      have nextRegs : LoopRegs next table total (i+width) k := by
        constructor <;>
          simp [next, g, f, e, d, c, b, a, pc_read, flags_read, write_read] <;>
          first | exact regs.tableReg | exact regs.limit
      have nextMem := step.kept.memory.trans mem
      have tailCount : i + width + tail.sum = total := by simpa [Nat.add_assoc] using within
      obtain ⟨final, rest, returned, value⟩ := ih (i+width) k tailCount (by omega)
        (fun n found => positive n (List.mem_cons_of_mem _ found)) encoded.2 h13.2 nextMem nextRegs
      have link : continuation next = continuation s :=
        step.kept.registers 30 (by unfold clobbered; decide)
      exact ⟨final, step.trans rest, returned.trans link, value⟩

end Discv5.Model.MsgField.ARM64
