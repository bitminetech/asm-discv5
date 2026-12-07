import Models.Discv5NodeRemoveRISCV64Replay
import Proofs.Discv5NodeRemoveRISCV64
import Proofs.Discv5NodeCountRISCV64Data

namespace Discv5.Model.NodeRemove.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine Site Encoding)

set_option maxRecDepth 20000

theorem Preserves.refl (s : Machine) : Preserves s s :=
  ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩

theorem Preserves.trans {a b c : Machine} (first : Preserves a b) (next : Preserves b c) :
    Preserves a c :=
  ⟨fun register untouched => (next.registers register untouched).trans (first.registers register untouched),
    next.tags.trans first.tags, next.output.trans first.output,
    next.counter.trans first.counter, next.choice.trans first.choice⟩

theorem update_preserves (s : Machine) (register : Register) (value : RegisterType register)
    (allowed : writable register = true) : Preserves s (put s register value) := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  intro other untouched
  have unequal : other ≠ register := by
    intro equal
    subst other
    rw [allowed] at untouched
    contradiction
  exact read_put_other s register other value unequal

theorem execute_scalar_of_site {site : Site} (member : site ∈ sites) :
    executeLeaf site.instr = executeScalar site.scalar := by
  have shape := scalar_at member
  cases kind : site.encoding with
  | compressed word =>
    rw [kind] at shape
    simp only [executeLeaf, shape]
  | base word =>
    simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | contradiction | rfl

/-- The next-PC default comes from the fetched encoded width, including two-byte
compressed sites. The scalar instruction may replace the next PC before tick. -/
theorem retire_site {s updated : Machine} {site : Site} (member : site ∈ sites)
    (current target : Address) (atPC : s.regs.get? .PC = some current)
    (effect : (executeScalar site.scalar).run
      (put s .nextPC (current + BitVec.ofNat 64 site.encoding.width)) =
        .ok (.Retire_Success ()) updated)
    (atNext : updated.regs.get? .nextPC = some target) :
    (retireDecoded site.encoding.width site.instr).run s = .ok true (put updated .PC target) := by
  have readPC : (get_arch_pc ()).run s = .ok current s := run_read s .PC current atPC
  simp only [retireDecoded, run_bind, readPC, run_next_pc, execute_scalar_of_site member,
    effect, run_tick _ _ atNext, run_pure]

theorem read_x5 (s : Machine) (v : Address) (known : s.regs.get? .x5 = some v) :
    (rX_bits (r 5)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x5 v known]

theorem read_x6 (s : Machine) (v : Address) (known : s.regs.get? .x6 = some v) :
    (rX_bits (r 6)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x6 v known]

theorem read_x7 (s : Machine) (v : Address) (known : s.regs.get? .x7 = some v) :
    (rX_bits (r 7)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x7 v known]

theorem read_x10 (s : Machine) (v : Address) (known : s.regs.get? .x10 = some v) :
    (rX_bits (r 10)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x10 v known]

theorem read_x11 (s : Machine) (v : Address) (known : s.regs.get? .x11 = some v) :
    (rX_bits (r 11)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x11 v known]

theorem read_x17 (s : Machine) (v : Address) (known : s.regs.get? .x17 = some v) :
    (rX_bits (r 17)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x17 v known]

theorem read_x28 (s : Machine) (v : Address) (known : s.regs.get? .x28 = some v) :
    (rX_bits (r 28)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x28 v known]

theorem read_x29 (s : Machine) (v : Address) (known : s.regs.get? .x29 = some v) :
    (rX_bits (r 29)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x29 v known]

theorem read_x30 (s : Machine) (v : Address) (known : s.regs.get? .x30 = some v) :
    (rX_bits (r 30)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x30 v known]

theorem read_x31 (s : Machine) (v : Address) (known : s.regs.get? .x31 = some v) :
    (rX_bits (r 31)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x31 v known]

theorem read_x0 (s : Machine) : (rX_bits (r 0)).run s = .ok 0#64 s := rfl

theorem site6 (s : Machine) :
    (execute_UTYPE 1 (r 17) .LUI).run s =
      .ok (.Retire_Success ()) (put s .x17 4096#64) := rfl

theorem site7 (s : Machine) (source : Address)
    (known : s.regs.get? .x17 = some source) :
    (execute_ITYPE 2096 (r 17) (r 17) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x17 (source + (-2000#64))) := by
  simp only [execute_ITYPE, run_bind, run_pure, read_x17 s source known]
  rfl

theorem site9 (s : Machine) :
    (execute_ITYPE 442 (r 0) (r 28) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x28 442#64) := rfl

theorem site10 (s : Machine) :
    (execute_ITYPE 0 (r 0) (r 29) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x29 0#64) := rfl

theorem site21 (s : Machine) (source : Address)
    (known : s.regs.get? .x7 = some source) :
    (execute_ITYPE 448 (r 7) (r 7) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x7 (source + 448#64)) := by
  simp only [execute_ITYPE, run_bind, run_pure, read_x7 s source known]
  rfl

theorem site22 (s : Machine) (source : Address)
    (known : s.regs.get? .x28 = some source) :
    (execute_ITYPE 4095 (r 28) (r 28) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x28 (source + (-1#64))) := by
  simp only [execute_ITYPE, run_bind, run_pure, read_x28 s source known]
  rfl

theorem site8 (s : Machine) (root offset : Address)
    (base : s.regs.get? .x7 = some root) (step : s.regs.get? .x17 = some offset) :
    (execute_RTYPE (r 17) (r 7) (r 7) .ADD).run s =
      .ok (.Retire_Success ()) (put s .x7 (root + offset)) := by
  simp only [execute_RTYPE, run_bind, run_pure, read_x7 s root base, read_x17 s offset step]
  rfl

theorem site20 (s : Machine) (source : Address)
    (known : s.regs.get? .x7 = some source) :
    (execute_RTYPE (r 7) (r 0) (r 29) .ADD).run s =
      .ok (.Retire_Success ()) (put s .x29 source) := by
  simp only [execute_RTYPE, run_bind, run_pure, read_x7 s source known, read_x0]
  rw [BitVec.zero_add]
  rfl

theorem site3 (s : Machine) :
    (execute_ITYPE 1 (r 0) (r 17) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x17 1#64) := rfl

theorem site12 (s : Machine) :
    (execute_ITYPE 2 (r 0) (r 17) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x17 2#64) := rfl

theorem site25 (s : Machine) :
    (execute_ITYPE 1 (r 0) (r 30) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x30 1#64) := rfl

theorem site0 (s : Machine) (value : BitVec 8)
    (read : (vmem_read (r 11) 104#64 1 (.Load .Data) false false false).run s = .ok (.Ok value) s) :
    (execute_LOAD 104 (r 11) (r 5) true 1).run s =
      .ok (.Retire_Success ()) (put s .x5 (value.zeroExtend 64)) := by
  have granted : (vmem_read (r 11) (sign_extend (m := 64) (104 : BitVec 12))
      1 (.Load .Data) false false false).run s = .ok (.Ok value) s := read
  have asserted : ((assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, asserted, granted]
  rfl

theorem site1 (s : Machine) (value : BitVec 8)
    (read : (vmem_read (r 11) 105#64 1 (.Load .Data) false false false).run s = .ok (.Ok value) s) :
    (execute_LOAD 105 (r 11) (r 6) true 1).run s =
      .ok (.Retire_Success ()) (put s .x6 (value.zeroExtend 64)) := by
  have granted : (vmem_read (r 11) (sign_extend (m := 64) (105 : BitVec 12))
      1 (.Load .Data) false false false).run s = .ok (.Ok value) s := read
  have asserted : ((assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, asserted, granted]
  rfl

theorem site5 (s : Machine) (value : Address)
    (read : (vmem_read (r 10) 8#64 8 (.Load .Data) false false false).run s = .ok (.Ok value) s) :
    (execute_LOAD 8 (r 10) (r 7) false 8).run s =
      .ok (.Retire_Success ()) (put s .x7 (value)) := by
  have granted : (vmem_read (r 10) (sign_extend (m := 64) (8 : BitVec 12))
      8 (.Load .Data) false false false).run s = .ok (.Ok value) s := read
  have asserted : ((assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, asserted, granted]
  rw [show extend_value false value = value from BitVec.signExtend_eq value]
  rfl

theorem site11 (s : Machine) (value : BitVec 8)
    (read : (vmem_read (r 7) 104#64 1 (.Load .Data) false false false).run s = .ok (.Ok value) s) :
    (execute_LOAD 104 (r 7) (r 30) true 1).run s =
      .ok (.Retire_Success ()) (put s .x30 (value.zeroExtend 64)) := by
  have granted : (vmem_read (r 7) (sign_extend (m := 64) (104 : BitVec 12))
      1 (.Load .Data) false false false).run s = .ok (.Ok value) s := read
  have asserted : ((assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, asserted, granted]
  rfl

theorem site14 (s : Machine) (value : BitVec 8)
    (read : (vmem_read (r 7) 105#64 1 (.Load .Data) false false false).run s = .ok (.Ok value) s) :
    (execute_LOAD 105 (r 7) (r 30) true 1).run s =
      .ok (.Retire_Success ()) (put s .x30 (value.zeroExtend 64)) := by
  have granted : (vmem_read (r 7) (sign_extend (m := 64) (105 : BitVec 12))
      1 (.Load .Data) false false false).run s = .ok (.Ok value) s := read
  have asserted : ((assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, asserted, granted]
  rfl

theorem site17 (s : Machine) (value : Address)
    (read : (vmem_read (r 7) 120#64 8 (.Load .Data) false false false).run s = .ok (.Ok value) s) :
    (execute_LOAD 120 (r 7) (r 30) false 8).run s =
      .ok (.Retire_Success ()) (put s .x30 (value)) := by
  have granted : (vmem_read (r 7) (sign_extend (m := 64) (120 : BitVec 12))
      8 (.Load .Data) false false false).run s = .ok (.Ok value) s := read
  have asserted : ((assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, asserted, granted]
  rw [show extend_value false value = value from BitVec.signExtend_eq value]
  rfl

theorem site18 (s : Machine) (value : Address)
    (read : (vmem_read (r 29) 120#64 8 (.Load .Data) false false false).run s = .ok (.Ok value) s) :
    (execute_LOAD 120 (r 29) (r 31) false 8).run s =
      .ok (.Retire_Success ()) (put s .x31 (value)) := by
  have granted : (vmem_read (r 29) (sign_extend (m := 64) (120 : BitVec 12))
      8 (.Load .Data) false false false).run s = .ok (.Ok value) s := read
  have asserted : ((assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, asserted, granted]
  rw [show extend_value false value = value from BitVec.signExtend_eq value]
  rfl

theorem site29 (s : Machine) (value : Address)
    (read : (vmem_read (r 10) 24#64 8 (.Load .Data) false false false).run s = .ok (.Ok value) s) :
    (execute_LOAD 24 (r 10) (r 30) false 8).run s =
      .ok (.Retire_Success ()) (put s .x30 (value)) := by
  have granted : (vmem_read (r 10) (sign_extend (m := 64) (24 : BitVec 12))
      8 (.Load .Data) false false false).run s = .ok (.Ok value) s := read
  have asserted : ((assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, asserted, granted]
  rw [show extend_value false value = value from BitVec.signExtend_eq value]
  rfl

theorem site4 (s : Machine) (current a : Address) (other : Address)
    (rightKnown : s.regs.get? .x17 = some other)
    (knownPC : s.regs.get? .PC = some current) (leftKnown : s.regs.get? .x5 = some a)
    (aligned : Sail.BitVec.access (current + 94#64) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE 94 (r 17) (r 5) .BNE).run s =
      .ok (.Retire_Success ()) (if a ≠ other then put s .nextPC (current + 94#64) else s) := by
  have offset : sign_extend (m := 64) (94 : BitVec 13) = 94#64 := rfl
  simp only [execute_BTYPE, run_bind, read_x5 s a leftKnown, read_x17 s other rightKnown, offset]
  by_cases same : a = other <;>
    simp [same, run_read s .PC current knownPC, permit_jump s _ aligned compressed, RETIRE_SUCCESS]

theorem site13 (s : Machine) (current a : Address) (other : Address)
    (rightKnown : s.regs.get? .x17 = some other)
    (knownPC : s.regs.get? .PC = some current) (leftKnown : s.regs.get? .x30 = some a)
    (aligned : Sail.BitVec.access (current + 30#64) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE 30 (r 17) (r 30) .BNE).run s =
      .ok (.Retire_Success ()) (if a ≠ other then put s .nextPC (current + 30#64) else s) := by
  have offset : sign_extend (m := 64) (30 : BitVec 13) = 30#64 := rfl
  simp only [execute_BTYPE, run_bind, read_x30 s a leftKnown, read_x17 s other rightKnown, offset]
  by_cases same : a = other <;>
    simp [same, run_read s .PC current knownPC, permit_jump s _ aligned compressed, RETIRE_SUCCESS]

theorem site15 (s : Machine) (current a : Address) (other : Address)
    (rightKnown : s.regs.get? .x6 = some other)
    (knownPC : s.regs.get? .PC = some current) (leftKnown : s.regs.get? .x30 = some a)
    (aligned : Sail.BitVec.access (current + 22#64) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE 22 (r 6) (r 30) .BNE).run s =
      .ok (.Retire_Success ()) (if a ≠ other then put s .nextPC (current + 22#64) else s) := by
  have offset : sign_extend (m := 64) (22 : BitVec 13) = 22#64 := rfl
  simp only [execute_BTYPE, run_bind, read_x30 s a leftKnown, read_x6 s other rightKnown, offset]
  by_cases same : a = other <;>
    simp [same, run_read s .PC current knownPC, permit_jump s _ aligned compressed, RETIRE_SUCCESS]

theorem site16 (s : Machine) (current a : Address)
    (knownPC : s.regs.get? .PC = some current) (leftKnown : s.regs.get? .x29 = some a)
    (aligned : Sail.BitVec.access (current + 16#64) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE 16 (r 0) (r 29) .BEQ).run s =
      .ok (.Retire_Success ()) (if a = 0#64 then put s .nextPC (current + 16#64) else s) := by
  have offset : sign_extend (m := 64) (16 : BitVec 13) = 16#64 := rfl
  simp only [execute_BTYPE, run_bind, read_x29 s a leftKnown, read_x0, offset]
  by_cases same : a = 0#64 <;>
    simp [same, run_read s .PC current knownPC, permit_jump s _ aligned compressed, RETIRE_SUCCESS]

theorem site24 (s : Machine) (current a : Address)
    (knownPC : s.regs.get? .PC = some current) (leftKnown : s.regs.get? .x29 = some a)
    (aligned : Sail.BitVec.access (current + 26#64) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE 26 (r 0) (r 29) .BEQ).run s =
      .ok (.Retire_Success ()) (if a = 0#64 then put s .nextPC (current + 26#64) else s) := by
  have offset : sign_extend (m := 64) (26 : BitVec 13) = 26#64 := rfl
  simp only [execute_BTYPE, run_bind, read_x29 s a leftKnown, read_x0, offset]
  by_cases same : a = 0#64 <;>
    simp [same, run_read s .PC current knownPC, permit_jump s _ aligned compressed, RETIRE_SUCCESS]

theorem site23 (s : Machine) (current a : Address)
    (knownPC : s.regs.get? .PC = some current) (leftKnown : s.regs.get? .x28 = some a)
    (aligned : Sail.BitVec.access (current + (-42#64)) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE 8150 (r 0) (r 28) .BNE).run s =
      .ok (.Retire_Success ()) (if a ≠ 0#64 then put s .nextPC (current + (-42#64)) else s) := by
  have offset : sign_extend (m := 64) (8150 : BitVec 13) = (-42#64) := rfl
  simp only [execute_BTYPE, run_bind, read_x28 s a leftKnown, read_x0, offset]
  by_cases same : a = 0#64
  · subst a
    simp only [bne_self_eq_false, run_pure, ite_false, Bool.false_eq_true]
    rfl
  · rw [if_pos same]
    simp only [bne_iff_ne.mpr same, run_pure, if_true, run_bind,
      run_read s .PC current knownPC, permit_jump s _ aligned compressed]

theorem run_return (s : Machine) (target next : Address)
    (atLink : s.regs.get? .x1 = some target) (atNext : s.regs.get? .nextPC = some next)
    (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (noLandingPad : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (execute_JALR 0 (r 1) (r 0)).run s =
      .ok (.Retire_Success ()) (put s .nextPC target) :=
  run_link_return s target next atLink atNext aligned compressed noLandingPad


theorem site19 (s : Machine) (current a other : Address)
    (rightKnown : s.regs.get? .x31 = some other)
    (knownPC : s.regs.get? .PC = some current) (leftKnown : s.regs.get? .x30 = some a)
    (aligned : Sail.BitVec.access (current + 6#64) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE 6 (r 31) (r 30) .BLTU).run s =
      .ok (.Retire_Success ()) (if a.toNat < other.toNat then put s .nextPC (current + 6#64) else s) := by
  have offset : sign_extend (m := 64) (6 : BitVec 13) = 6#64 := rfl
  simp only [execute_BTYPE, run_bind, read_x30 s a leftKnown, read_x31 s other rightKnown, offset]
  have ordering : zopz0zI_u a other = decide (a.toNat < other.toNat) := by
    apply Bool.eq_iff_iff.mpr
    simp [zopz0zI_u, Sail.BitVec.toNatInt]
  rw [ordering]
  by_cases take : a.toNat < other.toNat
  · simp only [take, if_true, decide_true, run_pure, run_bind, run_read s .PC current knownPC,
      permit_jump s _ aligned compressed]
  · simp [take, RETIRE_SUCCESS]

end Discv5.Model.NodeRemove.RISCV64
