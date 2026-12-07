import Models.Discv5MsgFieldRISCV64Replay
import Proofs.Discv5MsgFieldRISCV64
import Proofs.Discv5NodeCountRISCV64Data

namespace Discv5.Model.MsgField.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine Site Encoding)

set_option maxRecDepth 20000

theorem Preserves.refl (s : Machine) : Preserves s s :=
  ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Preserves.trans {a b c : Machine} (first : Preserves a b) (next : Preserves b c) :
    Preserves a c :=
  ⟨fun register untouched => (next.registers register untouched).trans (first.registers register untouched),
    next.memory.trans first.memory, next.tags.trans first.tags, next.output.trans first.output,
    next.counter.trans first.counter, next.choice.trans first.choice⟩

theorem update_preserves (s : Machine) (register : Register) (value : RegisterType register)
    (allowed : writable register = true) : Preserves s (put s register value) := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl⟩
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
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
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

theorem read_x28 (s : Machine) (v : Address) (known : s.regs.get? .x28 = some v) :
    (rX_bits (r 28)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x28 v known]

theorem read_x17 (s : Machine) (v : Address) (known : s.regs.get? .x17 = some v) :
    (rX_bits (r 17)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x17 v known]

theorem read_x29 (s : Machine) (v : Address) (known : s.regs.get? .x29 = some v) :
    (rX_bits (r 29)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x29 v known]

private theorem read_x0 (s : Machine) : (rX_bits (r 0)).run s = .ok 0#64 s := rfl

theorem site0 (s : Machine) :
    (execute_UTYPE 6 (r 17) .LUI).run s =
      .ok (.Retire_Success ()) (put s .x17 24576#64) := rfl

theorem site6 (s : Machine) :
    (execute_ITYPE 1 (r 0) (r 6) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x6 1#64) := rfl

theorem site15 (s : Machine) :
    (execute_ITYPE 0 (r 0) (r 10) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x10 0#64) := rfl

theorem site1 (s : Machine) (source : Address)
    (known : s.regs.get? .x17 = some source) :
    (execute_ITYPE 3296 (r 17) (r 17) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x17 (source + (-800#64))) := by
  simp only [execute_ITYPE, run_bind, run_pure, read_x17 s source known]
  rfl

theorem site11 (s : Machine) (source : Address)
    (known : s.regs.get? .x11 = some source) :
    (execute_ITYPE 4095 (r 11) (r 11) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x11 (source + (-1#64))) := by
  simp only [execute_ITYPE, run_bind, run_pure, read_x11 s source known]
  rfl

theorem site2 (s : Machine) (left right : Address)
    (leftKnown : s.regs.get? .x10 = some left) (rightKnown : s.regs.get? .x17 = some right) :
    (execute_RTYPE (r 17) (r 10) (r 5) .ADD).run s =
      .ok (.Retire_Success ()) (put s .x5 (left + right)) := by
  simp only [execute_RTYPE, run_bind, run_pure, read_x10 s left leftKnown, read_x17 s right rightKnown]
  rfl

theorem site4 (s : Machine) (left right : Address)
    (leftKnown : s.regs.get? .x5 = some left) (rightKnown : s.regs.get? .x6 = some right) :
    (execute_RTYPE (r 6) (r 5) (r 5) .ADD).run s =
      .ok (.Retire_Success ()) (put s .x5 (left + right)) := by
  simp only [execute_RTYPE, run_bind, run_pure, read_x5 s left leftKnown, read_x6 s right rightKnown]
  rfl

theorem site9 (s : Machine) (left right : Address)
    (leftKnown : s.regs.get? .x28 = some left) (rightKnown : s.regs.get? .x5 = some right) :
    (execute_RTYPE (r 5) (r 28) (r 28) .ADD).run s =
      .ok (.Retire_Success ()) (put s .x28 (left + right)) := by
  simp only [execute_RTYPE, run_bind, run_pure, read_x28 s left leftKnown, read_x5 s right rightKnown]
  rfl

theorem site13 (s : Machine) (left right : Address)
    (leftKnown : s.regs.get? .x6 = some left) (rightKnown : s.regs.get? .x29 = some right) :
    (execute_RTYPE (r 29) (r 6) (r 6) .ADD).run s =
      .ok (.Retire_Success ()) (put s .x6 (left + right)) := by
  simp only [execute_RTYPE, run_bind, run_pure, read_x6 s left leftKnown, read_x29 s right rightKnown]
  rfl

theorem site17 (s : Machine) (source : Address) (known : s.regs.get? .x28 = some source) :
    (execute_RTYPE (r 28) (r 0) (r 10) .ADD).run s =
      .ok (.Retire_Success ()) (put s .x10 source) := by
  simp only [execute_RTYPE, run_bind, run_pure, read_x28 s source known, read_x0]
  rw [BitVec.zero_add]
  rfl

theorem site8 (s : Machine) (source : Address) (known : s.regs.get? .x6 = some source) :
    (execute_SHIFTIOP 5 (r 6) (r 28) .SLLI).run s =
      .ok (.Retire_Success ()) (put s .x28 (source <<< (5 : Nat))) := by
  simp only [execute_SHIFTIOP, run_bind, run_pure, read_x6 s source known]
  rfl

theorem site3 (s : Machine) (value : Address)
    (read : (vmem_read (r 5) 8#64 8 (.Load .Data) false false false).run s = .ok (.Ok value) s) :
    (execute_LOAD 8 (r 5) (r 6) false 8).run s =
      .ok (.Retire_Success ()) (put s .x6 value) := by
  have granted : (vmem_read (r 5) (sign_extend (m := 64) (8 : BitVec 12))
      8 (.Load .Data) false false false).run s = .ok (.Ok value) s := read
  have asserted : ((assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, asserted, granted]
  rw [show extend_value false value = value from BitVec.signExtend_eq value]
  rfl

theorem site5 (s : Machine) (value : Address)
    (read : (vmem_read (r 5) 24#64 8 (.Load .Data) false false false).run s = .ok (.Ok value) s) :
    (execute_LOAD 24 (r 5) (r 7) false 8).run s =
      .ok (.Retire_Success ()) (put s .x7 value) := by
  have granted : (vmem_read (r 5) (sign_extend (m := 64) (24 : BitVec 12))
      8 (.Load .Data) false false false).run s = .ok (.Ok value) s := read
  have asserted : ((assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, asserted, granted]
  rw [show extend_value false value = value from BitVec.signExtend_eq value]
  rfl

theorem site12 (s : Machine) (value : Address)
    (read : (vmem_read (r 28) 24#64 8 (.Load .Data) false false false).run s = .ok (.Ok value) s) :
    (execute_LOAD 24 (r 28) (r 29) false 8).run s =
      .ok (.Retire_Success ()) (put s .x29 value) := by
  have granted : (vmem_read (r 28) (sign_extend (m := 64) (24 : BitVec 12))
      8 (.Load .Data) false false false).run s = .ok (.Ok value) s := read
  have asserted : ((assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, asserted, granted]
  rw [show extend_value false value = value from BitVec.signExtend_eq value]
  rfl

theorem site7 (s : Machine) (current a : Address) (other : Address)
    (rightKnown : s.regs.get? .x7 = some other)
    (knownPC : s.regs.get? .PC = some current) (leftKnown : s.regs.get? .x6 = some a)
    (aligned : Sail.BitVec.access (current + 22#64) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE 22 (r 7) (r 6) .BGEU).run s =
      .ok (.Retire_Success ()) (if other.toNat ≤ a.toNat then put s .nextPC (current + 22#64) else s) := by
  have offset : sign_extend (m := 64) (22 : BitVec 13) = 22#64 := rfl
  simp only [execute_BTYPE, run_bind, read_x6 s a leftKnown, read_x7 s other rightKnown, offset]
  have ordering : zopz0zKzJ_u a other = decide (other.toNat ≤ a.toNat) := by
    apply Bool.eq_iff_iff.mpr
    simp [zopz0zKzJ_u, Sail.BitVec.toNatInt]
  rw [ordering]
  by_cases take : other.toNat ≤ a.toNat
  · simp only [take, if_true, decide_true, run_pure, run_bind, run_read s .PC current knownPC,
      permit_jump s _ aligned compressed]
  · simp [take, RETIRE_SUCCESS]

theorem site10 (s : Machine) (current a : Address)
    (knownPC : s.regs.get? .PC = some current) (leftKnown : s.regs.get? .x11 = some a)
    (aligned : Sail.BitVec.access (current + 16#64) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE 16 (r 0) (r 11) .BEQ).run s =
      .ok (.Retire_Success ()) (if a = 0#64 then put s .nextPC (current + 16#64) else s) := by
  have offset : sign_extend (m := 64) (16 : BitVec 13) = 16#64 := rfl
  simp only [execute_BTYPE, run_bind, read_x11 s a leftKnown, read_x0, offset]
  by_cases same : a = 0#64 <;>
    simp [same, run_read s .PC current knownPC, permit_jump s _ aligned compressed, RETIRE_SUCCESS]

private theorem jump_relative (s : Machine) (current next offset : Address) (imm : BitVec 21)
    (distance : sign_extend (m := 64) imm = offset)
    (knownPC : s.regs.get? .PC = some current) (knownNext : s.regs.get? .nextPC = some next)
    (aligned : Sail.BitVec.access (current + offset) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_JAL imm (r 0)).run s =
      .ok (.Retire_Success ()) (put s .nextPC (current + offset)) := by
  have nextPC : (get_next_pc ()).run s = .ok next s := run_read s .nextPC next knownNext
  simp only [execute_JAL, run_bind, nextPC, run_read s .PC current knownPC, distance,
    permit_jump s _ aligned compressed]
  rfl

theorem site14 (s : Machine) (current next : Address)
    (knownPC : s.regs.get? .PC = some current) (knownNext : s.regs.get? .nextPC = some next)
    (aligned : Sail.BitVec.access (current + (-20#64)) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_JAL 2097132 (r 0)).run s =
      .ok (.Retire_Success ()) (put s .nextPC (current + (-20#64))) := by
  exact jump_relative s current next (-20#64) (BitVec.ofNat 21 2097132)
    (by decide +kernel) knownPC knownNext aligned compressed

theorem run_return (s : Machine) (target next : Address)
    (atLink : s.regs.get? .x1 = some target) (atNext : s.regs.get? .nextPC = some next)
    (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (noLandingPad : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (execute_JALR 0 (r 1) (r 0)).run s =
      .ok (.Retire_Success ()) (put s .nextPC target) :=
  run_link_return s target next atLink atNext aligned compressed noLandingPad

end Discv5.Model.MsgField.RISCV64
