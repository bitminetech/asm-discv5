import Models.Discv5ResultRecordRISCV64Replay
import Proofs.Discv5ResultRecordRISCV64
import Proofs.Discv5NodeCountRISCV64Data

namespace Discv5.Model.ResultRecord.RISCV64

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
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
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

theorem read_x10 (s : Machine) (v : Address) (known : s.regs.get? .x10 = some v) :
    (rX_bits (r 10)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x10 v known]

theorem read_x11 (s : Machine) (v : Address) (known : s.regs.get? .x11 = some v) :
    (rX_bits (r 11)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x11 v known]

private theorem read_x0 (s : Machine) : (rX_bits (r 0)).run s = .ok 0#64 s := rfl

theorem site1 (s : Machine) (value : Address)
    (read : (vmem_read (r 10) 8#64 8 (.Load .Data) false false false).run s = .ok (.Ok value) s) :
    (execute_LOAD 8 (r 10) (r 5) false 8).run s =
      .ok (.Retire_Success ()) (put s .x5 value) := by
  have granted : (vmem_read (r 10) (sign_extend (m := 64) (8 : BitVec 12))
      8 (.Load .Data) false false false).run s = .ok (.Ok value) s := read
  have asserted : ((assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, asserted, granted]
  rw [show extend_value false value = value from BitVec.signExtend_eq value]
  rfl

theorem site2 (s : Machine) (value : Address)
    (read : (vmem_read (r 5) 184#64 8 (.Load .Data) false false false).run s = .ok (.Ok value) s) :
    (execute_LOAD 184 (r 5) (r 11) false 8).run s =
      .ok (.Retire_Success ()) (put s .x11 value) := by
  have granted : (vmem_read (r 5) (sign_extend (m := 64) (184 : BitVec 12))
      8 (.Load .Data) false false false).run s = .ok (.Ok value) s := read
  have asserted : ((assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, asserted, granted]
  rw [show extend_value false value = value from BitVec.signExtend_eq value]
  rfl

theorem site6 (s : Machine) (value : Address)
    (read : (vmem_read (r 11) 136#64 8 (.Load .Data) false false false).run s = .ok (.Ok value) s) :
    (execute_LOAD 136 (r 11) (r 11) false 8).run s =
      .ok (.Retire_Success ()) (put s .x11 value) := by
  have granted : (vmem_read (r 11) (sign_extend (m := 64) (136 : BitVec 12))
      8 (.Load .Data) false false false).run s = .ok (.Ok value) s := read
  have asserted : ((assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, asserted, granted]
  rw [show extend_value false value = value from BitVec.signExtend_eq value]
  rfl

theorem site3 (s : Machine) (source : Address)
    (known : s.regs.get? .x5 = some source) :
    (execute_ITYPE 192 (r 5) (r 10) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x10 (source + 192#64)) := by
  simp only [execute_ITYPE, run_bind, run_pure, read_x5 s source known]
  rfl

theorem site5 (s : Machine) (source : Address)
    (known : s.regs.get? .x11 = some source) :
    (execute_ITYPE 144 (r 11) (r 10) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x10 (source + 144#64)) := by
  simp only [execute_ITYPE, run_bind, run_pure, read_x11 s source known]
  rfl

theorem site0 (s : Machine) (current a : Address)
    (knownPC : s.regs.get? .PC = some current) (leftKnown : s.regs.get? .x11 = some a)
    (aligned : Sail.BitVec.access (current + 16#64) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE 16 (r 0) (r 11) .BNE).run s =
      .ok (.Retire_Success ()) (if a ≠ 0#64 then put s .nextPC (current + 16#64) else s) := by
  have offset : sign_extend (m := 64) (16 : BitVec 13) = 16#64 := rfl
  simp only [execute_BTYPE, run_bind, read_x11 s a leftKnown, read_x0, offset]
  by_cases same : a = 0#64 <;>
    simp [same, run_read s .PC current knownPC, permit_jump s _ aligned compressed, RETIRE_SUCCESS]

theorem run_return (s : Machine) (target next : Address)
    (atLink : s.regs.get? .x1 = some target) (atNext : s.regs.get? .nextPC = some next)
    (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (noLandingPad : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (execute_JALR 0 (r 1) (r 0)).run s =
      .ok (.Retire_Success ()) (put s .nextPC target) :=
  run_link_return s target next atLink atNext aligned compressed noLandingPad

end Discv5.Model.ResultRecord.RISCV64
