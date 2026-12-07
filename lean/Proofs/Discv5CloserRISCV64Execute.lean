import Models.Discv5CloserRISCV64Replay
import Proofs.Discv5CloserRISCV64
import Proofs.RISCV64LinuxRAM

namespace Discv5.Model.Closer.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine Site Encoding)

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
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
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

private theorem read_x5 (s : Machine) (v : Address) (known : s.regs.get? .x5 = some v) :
    (rX_bits (r 5)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x5 v known]

private theorem read_x6 (s : Machine) (v : Address) (known : s.regs.get? .x6 = some v) :
    (rX_bits (r 6)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x6 v known]

private theorem read_x7 (s : Machine) (v : Address) (known : s.regs.get? .x7 = some v) :
    (rX_bits (r 7)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x7 v known]

private theorem read_x10 (s : Machine) (v : Address) (known : s.regs.get? .x10 = some v) :
    (rX_bits (r 10)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x10 v known]

private theorem read_x11 (s : Machine) (v : Address) (known : s.regs.get? .x11 = some v) :
    (rX_bits (r 11)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x11 v known]

private theorem read_x12 (s : Machine) (v : Address) (known : s.regs.get? .x12 = some v) :
    (rX_bits (r 12)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x12 v known]

private theorem read_x28 (s : Machine) (v : Address) (known : s.regs.get? .x28 = some v) :
    (rX_bits (r 28)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x28 v known]

theorem run_address_a (s : Machine) (a i : Address)
    (address : s.regs.get? .x10 = some a) (index : s.regs.get? .x5 = some i) :
    (execute_RTYPE (r 5) (r 10) (r 6) .ADD).run s =
      .ok (.Retire_Success ()) (put s .x6 (a + i)) := by
  simp only [execute_RTYPE, run_bind, run_pure, read_x10 s a address, read_x5 s i index]
  rfl

theorem run_load_a (s : Machine) (byte : BitVec 8)
    (read : (vmem_read (r 6) 0#64 1 (.Load .Data) false false false).run s = .ok (.Ok byte) s) :
    (execute_LOAD 0 (r 6) (r 6) true 1).run s =
      .ok (.Retire_Success ()) (put s .x6 (byte.zeroExtend 64)) := by
  have granted : (vmem_read (r 6) (sign_extend (m := 64) (0 : BitVec 12))
      1 (.Load .Data) false false false).run s = .ok (.Ok byte) s := read
  have asserted : ((assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, asserted, granted]
  rfl

theorem run_address_b (s : Machine) (a i : Address)
    (address : s.regs.get? .x11 = some a) (index : s.regs.get? .x5 = some i) :
    (execute_RTYPE (r 5) (r 11) (r 7) .ADD).run s =
      .ok (.Retire_Success ()) (put s .x7 (a + i)) := by
  simp only [execute_RTYPE, run_bind, run_pure, read_x11 s a address, read_x5 s i index]
  rfl

theorem run_load_b (s : Machine) (byte : BitVec 8)
    (read : (vmem_read (r 7) 0#64 1 (.Load .Data) false false false).run s = .ok (.Ok byte) s) :
    (execute_LOAD 0 (r 7) (r 7) true 1).run s =
      .ok (.Retire_Success ()) (put s .x7 (byte.zeroExtend 64)) := by
  have granted : (vmem_read (r 7) (sign_extend (m := 64) (0 : BitVec 12))
      1 (.Load .Data) false false false).run s = .ok (.Ok byte) s := read
  have asserted : ((assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, asserted, granted]
  rfl

theorem run_address_target (s : Machine) (a i : Address)
    (address : s.regs.get? .x12 = some a) (index : s.regs.get? .x5 = some i) :
    (execute_RTYPE (r 5) (r 12) (r 28) .ADD).run s =
      .ok (.Retire_Success ()) (put s .x28 (a + i)) := by
  simp only [execute_RTYPE, run_bind, run_pure, read_x12 s a address, read_x5 s i index]
  rfl

theorem run_load_target (s : Machine) (byte : BitVec 8)
    (read : (vmem_read (r 28) 0#64 1 (.Load .Data) false false false).run s = .ok (.Ok byte) s) :
    (execute_LOAD 0 (r 28) (r 28) true 1).run s =
      .ok (.Retire_Success ()) (put s .x28 (byte.zeroExtend 64)) := by
  have granted : (vmem_read (r 28) (sign_extend (m := 64) (0 : BitVec 12))
      1 (.Load .Data) false false false).run s = .ok (.Ok byte) s := read
  have asserted : ((assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, asserted, granted]
  rfl

theorem run_mask_a (s : Machine) (v target : Address)
    (value : s.regs.get? .x6 = some v) (key : s.regs.get? .x28 = some target) :
    (execute_RTYPE (r 28) (r 6) (r 6) .XOR).run s =
      .ok (.Retire_Success ()) (put s .x6 (v ^^^ target)) := by
  simp only [execute_RTYPE, run_bind, run_pure, read_x6 s v value, read_x28 s target key]
  rfl

theorem run_mask_b (s : Machine) (v target : Address)
    (value : s.regs.get? .x7 = some v) (key : s.regs.get? .x28 = some target) :
    (execute_RTYPE (r 28) (r 7) (r 7) .XOR).run s =
      .ok (.Retire_Success ()) (put s .x7 (v ^^^ target)) := by
  simp only [execute_RTYPE, run_bind, run_pure, read_x7 s v value, read_x28 s target key]
  rfl

theorem run_start (s : Machine) :
    (execute_ITYPE 0 (r 0) (r 5) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x5 0#64) := rfl

theorem run_inc (s : Machine) (i : Address) (index : s.regs.get? .x5 = some i) :
    (execute_ITYPE 1 (r 5) (r 5) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x5 (i + 1#64)) := by
  simp only [execute_ITYPE, run_bind, run_pure, read_x5 s i index]
  rfl

theorem run_set_limit (s : Machine) :
    (execute_ITYPE 32 (r 0) (r 28) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x28 32#64) := rfl

theorem run_equal (s : Machine) :
    (execute_ITYPE 0 (r 0) (r 10) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x10 0#64) := rfl

private theorem lt_unsigned (a b : Address) :
    zopz0zI_u a b = decide (a.toNat < b.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp [zopz0zI_u, Sail.BitVec.toNatInt]

theorem run_order (s : Machine) (a b : Address)
    (knownA : s.regs.get? .x6 = some a) (knownB : s.regs.get? .x7 = some b) :
    (execute_RTYPE (r 7) (r 6) (r 10) .SLTU).run s =
      .ok (.Retire_Success ()) (put s .x10 (if a.toNat < b.toNat then 1#64 else 0#64)) := by
  simp only [execute_RTYPE, run_bind, run_pure, read_x6 s a knownA, read_x7 s b knownB, lt_unsigned]
  by_cases order : a.toNat < b.toNat
  · rw [if_pos order, decide_eq_true order]
    rfl
  · rw [if_neg order, decide_eq_false order]
    rfl

theorem run_diff_jump (s : Machine) (current a b : Address)
    (knownPC : s.regs.get? .PC = some current)
    (knownA : s.regs.get? .x6 = some a) (knownB : s.regs.get? .x7 = some b)
    (aligned : Sail.BitVec.access (current + 18#64) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE 18 (r 7) (r 6) .BNE).run s =
      .ok (.Retire_Success ()) (if a = b then s else put s .nextPC (current + 18#64)) := by
  have offset : sign_extend (m := 64) (18 : BitVec 13) = 18#64 := rfl
  simp only [execute_BTYPE, run_bind, read_x6 s a knownA, read_x7 s b knownB, offset]
  by_cases equal : a = b
  · simp [equal, RETIRE_SUCCESS]
  · rw [if_neg equal]
    simp only [bne_iff_ne.mpr equal, run_pure, if_true, run_bind,
      run_read s .PC current knownPC, permit_jump s _ aligned compressed]

theorem run_loop_jump (s : Machine) (current i : Address)
    (knownPC : s.regs.get? .PC = some current)
    (counter : s.regs.get? .x5 = some i) (limit : s.regs.get? .x28 = some 32#64)
    (aligned : Sail.BitVec.access (current - 42#64) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE 8150 (r 28) (r 5) .BLTU).run s =
      .ok (.Retire_Success ()) (if i.toNat < 32 then put s .nextPC (current - 42#64) else s) := by
  have offset : sign_extend (m := 64) (8150 : BitVec 13) = -42#64 := rfl
  have test : zopz0zI_u i 32#64 = decide (i.toNat < 32) := lt_unsigned i 32#64
  have dest : current + (-42#64) = current - 42#64 := by rw [BitVec.sub_eq_add_neg]
  simp only [execute_BTYPE, run_bind, read_x5 s i counter, read_x28 s 32#64 limit, offset, test]
  by_cases loop : i.toNat < 32
  · simp only [loop, decide_true, run_pure, if_true, run_bind, run_read s .PC current knownPC,
      dest, permit_jump s _ aligned compressed]
  · simp [loop, RETIRE_SUCCESS]

theorem run_return (s : Machine) (target next : Address)
    (atLink : s.regs.get? .x1 = some target) (atNext : s.regs.get? .nextPC = some next)
    (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (noLandingPad : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (execute_JALR 0 (r 1) (r 0)).run s =
      .ok (.Retire_Success ()) (put s .nextPC target) :=
  run_link_return s target next atLink atNext aligned compressed noLandingPad

end Discv5.Model.Closer.RISCV64
