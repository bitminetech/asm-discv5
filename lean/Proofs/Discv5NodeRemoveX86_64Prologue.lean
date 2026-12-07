import Proofs.Discv5NodeRemoveX86_64Memory

namespace Discv5.Model.NodeRemove.X86_64
open X86 Discv5.Baseline
open Discv5.Reference.NodeCount (slotAddress resultAddress slots)

def prefixTrace (base : Address) (s : Cpu) : List Observation :=
  [(sitePC base 0, some (.read (removed s + 104) 1)),
   (sitePC base 1, some (.read (removed s + 105) 1)),
   (sitePC base 2, some (.write (removed s + 104) 1))] ++ noAccess base [3, 4]

def scanStartTrace (base : Address) (s : Cpu) : List Observation :=
  [(sitePC base 5, some (.read (scratch s + 8) 8))] ++ noAccess base [6, 7, 8]

abbrev StoreSeparate (base a : Address) (size : Nat) : Prop :=
  ∀ site : Fin 31, ∀ i < (instructionAt site).len, ∀ j < size,
    a + BitVec.ofNat 64 j ≠ sitePC base site + BitVec.ofNat 64 i

set_option maxRecDepth 8000 in
theorem prologue {base : Address} {s : Cpu} (start : Cursor base 0 s)
    (canonicalSites : ∀ site : Fin 31, canonical (sitePC base site) = true)
    (separated : StoreSeparate base (removed s + 104#64) 1) :
    ∃ t, FramedReplay base s (prefixTrace base s) t ∧
      Cursor base (if initialMarker s = 1#8 then 5 else 30) t ∧ t.mem = clear s ∧
      t.regs.rdx = (initialBucket s).zeroExtend 64 ∧ t.regs.rsp = s.regs.rsp := by
  let a := retire 0 s
  have ea := site0 s start.live
  have p0 := start.readOrCompute (next := 1) (width := 4) ea rfl (observe0 s)
  let b := retire 1 a
  have eb := site1 a p0.2.live
  have aRemoved : a.regs.rsi = removed s := by rw [ea.registers]; rfl
  have bRemoved : b.regs.rsi = removed s := by rw [eb.registers]; exact aRemoved
  have bm : b.mem = s.mem := eb.memory.trans ea.memory
  have ah : Cursor base 1 a := p0.2
  have p1 := ah.readOrCompute (next := 2) (width := 4) eb rfl (observe1 a)
  let c := retire 2 b
  have sc : Cursor base 2 b := p1.2
  have ec := site2 b sc.live
  have p2 := sc.store (next := 3) (size := .b) (width := 4) ec rfl (observe2 b)
    (bRemoved.symm ▸ separated)
  have cm : c.mem = clear s := by
    rw [ec.written, bRemoved, bm]
    exact write_byte _ _ 0
  let d := retire 3 c
  have ed := site3 c p2.2.live
  have p3 := p2.2.readOrCompute (next := 4) (width := 3) ed.1 rfl (expected := none) rfl
  let t := retire 4 d
  have p4 := branch4 p3.2 canonicalSites
  have flag : d.flags.zf = decide (initialMarker s = 1#8) := by
    rw [ed.2, ec.registers, eb.registers, ea.registers]
    exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using zeroExt_compare (initialMarker s) 1)
  have chosen : (if Cc.ne.eval d.flags then (30 : Fin 31) else 5) =
      (if initialMarker s = 1#8 then 5 else 30) := by
    simp only [Cc.eval, flag]
    by_cases member : initialMarker s = 1#8 <;> simp [member]
  have next : Cursor base (if initialMarker s = 1#8 then 5 else 30) t := chosen ▸ p4.2.1
  refine ⟨t, ?_, next, p4.2.2.2.trans (ed.1.memory.trans cm), ?_, ?_⟩
  · simpa [prefixTrace, noAccess, removed, aRemoved, bRemoved] using
      p0.1.trans (p1.1.trans (p2.1.trans (p3.1.trans p4.1)))
  · rw [p4.2.2.1, ed.1.registers, ec.registers, eb.registers]
    change (a.mem.read (a.regs.rsi + 105#64)).zeroExtend 64 = _
    rw [ea.memory, aRemoved]
    rfl
  · rw [p4.2.2.1, ed.1.registers, ec.registers, eb.registers, ea.registers]

theorem enter_scan {base table : Address} {s : Cpu} {bucket : BitVec 8}
    (start : Cursor base 5 s) (pointer : tableBase s = table)
    (bucketReg : s.regs.rdx = bucket.zeroExtend 64) :
    ∃ t, FramedReplay base s (scanStartTrace base s) t ∧ Cursor base 9 t ∧
      t.mem = s.mem ∧ t.regs.rsp = s.regs.rsp ∧ RoundRegs t table bucket 0 none := by
  let a := retire 5 s
  have ea := site5 s start.live
  have p5 := start.readOrCompute (next := 6) (width := 4) ea rfl (observe5 s)
  let b := retire 6 a
  have eb := site6 a p5.2.live
  have p6 := p5.2.readOrCompute (next := 7) (width := 7) eb rfl (expected := none) rfl
  let c := retire 7 b
  have ec := site7 b p6.2.live
  have p7 := p6.2.readOrCompute (next := 8) (width := 6) ec rfl (expected := none) rfl
  let t := retire 8 c
  have et := site8 c p7.2.live
  have p8 := p7.2.readOrCompute (next := 9) (width := 3) et rfl (expected := none) rfl
  refine ⟨t, p5.1.trans (p6.1.trans (p7.1.trans p8.1)), p8.2,
    et.memory.trans (ec.memory.trans (eb.memory.trans ea.memory)), ?_, ?_⟩
  · rw [et.registers, ec.registers, eb.registers, ea.registers]
  · constructor <;> rw [et.registers, ec.registers, eb.registers, ea.registers]
    · exact pointer.trans (slot_advance_zero table)
    · rfl
    · rfl
    · exact bucketReg
where
  slot_advance_zero (table : Address) : table = slotAddress table 0 := by
    simp [slotAddress, Discv5.Reference.NodeCount.slotSize]

end Discv5.Model.NodeRemove.X86_64
