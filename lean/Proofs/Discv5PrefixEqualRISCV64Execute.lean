import Models.Discv5PrefixEqualRISCV64Replay
import Proofs.Discv5PrefixEqualRISCV64
import Proofs.RISCV64LinuxRAM

namespace Discv5.Model.PrefixEqual.RISCV64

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
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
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

private theorem read_x13 (s : Machine) (v : Address) (known : s.regs.get? .x13 = some v) :
    (rX_bits (r 13)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x13 v known]

private theorem read_x14 (s : Machine) (v : Address) (known : s.regs.get? .x14 = some v) :
    (rX_bits (r 14)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x14 v known]

private theorem read_x15 (s : Machine) (v : Address) (known : s.regs.get? .x15 = some v) :
    (rX_bits (r 15)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x15 v known]

private theorem read_x10 (s : Machine) (v : Address) (known : s.regs.get? .x10 = some v) :
    (rX_bits (r 10)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x10 v known]

private theorem read_x11 (s : Machine) (v : Address) (known : s.regs.get? .x11 = some v) :
    (rX_bits (r 11)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x11 v known]

private theorem read_x12 (s : Machine) (v : Address) (known : s.regs.get? .x12 = some v) :
    (rX_bits (r 12)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x12 v known]

theorem run_limit (s : Machine) :
    (execute_ITYPE 8 (r 0) (r 5) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x5 8#64) := rfl

theorem run_clear (s : Machine) :
    (execute_ITYPE 0 (r 0) (r 6) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x6 0#64) := rfl

theorem run_load_left (s : Machine) (byte : BitVec 8)
    (read : (vmem_read (r 10) 0#64 1 (.Load .Data) false false false).run s = .ok (.Ok byte) s) :
    (execute_LOAD 0 (r 10) (r 13) true 1).run s =
      .ok (.Retire_Success ()) (put s .x13 (byte.zeroExtend 64)) := by
  have granted : (vmem_read (r 10) (sign_extend (m := 64) (0 : BitVec 12))
      1 (.Load .Data) false false false).run s = .ok (.Ok byte) s := read
  have asserted : ((assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, asserted, granted]
  rfl

theorem run_load_right (s : Machine) (byte : BitVec 8)
    (read : (vmem_read (r 11) 0#64 1 (.Load .Data) false false false).run s = .ok (.Ok byte) s) :
    (execute_LOAD 0 (r 11) (r 14) true 1).run s =
      .ok (.Retire_Success ()) (put s .x14 (byte.zeroExtend 64)) := by
  have granted : (vmem_read (r 11) (sign_extend (m := 64) (0 : BitVec 12))
      1 (.Load .Data) false false false).run s = .ok (.Ok byte) s := read
  have asserted : ((assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, asserted, granted]
  rfl

theorem run_xor (s : Machine) (a b : Address) (knownA : s.regs.get? .x13 = some a)
    (knownB : s.regs.get? .x14 = some b) :
    (execute_RTYPE (r 14) (r 13) (r 13) .XOR).run s =
      .ok (.Retire_Success ()) (put s .x13 (a ^^^ b)) := by
  simp only [execute_RTYPE, run_bind, run_pure, read_x13 s a knownA, read_x14 s b knownB]
  rfl

theorem run_or (s : Machine) (a b : Address) (old : s.regs.get? .x6 = some a)
    (difference : s.regs.get? .x13 = some b) :
    (execute_RTYPE (r 13) (r 6) (r 6) .OR).run s =
      .ok (.Retire_Success ()) (put s .x6 (a ||| b)) := by
  simp only [execute_RTYPE, run_bind, run_pure, read_x6 s a old, read_x13 s b difference]
  rfl

theorem run_inc_left (s : Machine) (a : Address) (known : s.regs.get? .x10 = some a) :
    (execute_ITYPE 1 (r 10) (r 10) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x10 (a + 1#64)) := by
  simp only [execute_ITYPE, run_bind, run_pure, read_x10 s a known]
  rfl

theorem run_inc_right (s : Machine) (a : Address) (known : s.regs.get? .x11 = some a) :
    (execute_ITYPE 1 (r 11) (r 11) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x11 (a + 1#64)) := by
  simp only [execute_ITYPE, run_bind, run_pure, read_x11 s a known]
  rfl

theorem run_decrement (s : Machine) (a : Address) (known : s.regs.get? .x12 = some a) :
    (execute_ITYPE 4088 (r 12) (r 12) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x12 (a - 8#64)) := by
  simp only [execute_ITYPE, run_bind, run_pure, read_x12 s a known, BitVec.sub_eq_add_neg]
  rfl

theorem run_result (s : Machine) (a : Address) (known : s.regs.get? .x6 = some a) :
    (execute_ITYPE 1 (r 6) (r 10) .SLTIU).run s =
      .ok (.Retire_Success ()) (put s .x10 (if a = 0#64 then 1#64 else 0#64)) := by
  have immediate : (sign_extend (m := 64) (1 : BitVec 12)) = 1#64 := rfl
  have test : (zopz0zI_u a 1#64) = decide (a = 0#64) := by
    apply Bool.eq_iff_iff.mpr
    simp only [zopz0zI_u, Sail.BitVec.toNatInt, decide_eq_true_eq, BitVec.toNat_ofNat]
    constructor
    · intro less
      apply BitVec.eq_of_toNat_eq
      change a.toNat = 0
      have small : a.toNat < 1 :=
        Int.ofNat_lt.mp (show (a.toNat : Int) < ((1 : Nat) : Int) from less)
      omega
    · intro equal
      subst a
      decide
  have bitResult : (zero_extend (m := 64) (bool_to_bit (decide (a = 0#64)))) =
      (if a = 0#64 then 1#64 else 0#64) := by
    by_cases zero : a = 0#64
    · rw [if_pos zero, decide_eq_true zero]
      rfl
    · rw [if_neg zero, decide_eq_false zero]
      rfl
  simp only [execute_ITYPE, run_bind, run_pure, read_x6 s a known, immediate, test, bitResult]
  rfl

theorem run_branch_zero (s : Machine) (current n : Address)
    (knownPC : s.regs.get? .PC = some current) (knownN : s.regs.get? .x12 = some n)
    (aligned : Sail.BitVec.access (current + 24#64) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE 24 (r 0) (r 12) .BEQ).run s =
      .ok (.Retire_Success ()) (if n = 0#64 then put s .nextPC (current + 24#64) else s) := by
  have zero : (rX_bits (r 0)).run s = .ok 0#64 s := rfl
  have offset : (sign_extend (m := 64) (24 : BitVec 13)) = 24#64 := rfl
  simp only [execute_BTYPE, run_bind, read_x12 s n knownN, zero, offset]
  by_cases taken : n = 0#64
  · rw [if_pos taken]
    simp only [taken, beq_self_eq_true, run_pure, if_true, run_bind,
      run_read s .PC current knownPC, permit_jump s _ aligned compressed]
  · rw [if_neg taken]
    simp [taken, RETIRE_SUCCESS]

theorem run_branch_low (s : Machine) (current n : Address)
    (knownPC : s.regs.get? .PC = some current) (knownN : s.regs.get? .x12 = some n)
    (threshold : s.regs.get? .x5 = some 8#64)
    (aligned : Sail.BitVec.access (current + 26#64) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE 26 (r 5) (r 12) .BLTU).run s =
      .ok (.Retire_Success ()) (if n.toNat < 8 then put s .nextPC (current + 26#64) else s) := by
  have test : zopz0zI_u n 8#64 = decide (n.toNat < 8) := by
    apply Bool.eq_iff_iff.mpr
    simp [zopz0zI_u, Sail.BitVec.toNatInt]
    exact Int.ofNat_lt
  have offset : (sign_extend (m := 64) (26 : BitVec 13)) = 26#64 := rfl
  simp only [execute_BTYPE, run_bind, read_x12 s n knownN, read_x5 s 8#64 threshold, test, offset]
  by_cases short : n.toNat < 8
  · simp only [short, decide_true, run_pure, if_true, run_bind,
      run_read s .PC current knownPC, permit_jump s _ aligned compressed]
  · simp [short, RETIRE_SUCCESS]

theorem run_sub_count (s : Machine) (n : Address)
    (known : s.regs.get? .x12 = some n) (threshold : s.regs.get? .x5 = some 8#64) :
    (execute_RTYPE (r 12) (r 5) (r 15) .SUB).run s =
      .ok (.Retire_Success ()) (put s .x15 (8#64 - n)) := by
  simp only [execute_RTYPE, run_bind, read_x5 s 8#64 threshold, read_x12 s n known, run_pure]
  rfl

theorem run_srl (s : Machine) (n value : Address)
    (count : s.regs.get? .x15 = some n) (input : s.regs.get? .x13 = some value) :
    (execute_RTYPE (r 15) (r 13) (r 13) .SRL).run s =
      .ok (.Retire_Success ()) (put s .x13 (value >>> (n.toNat % 64))) := by
  simp only [execute_RTYPE, run_bind, read_x13 s value input, read_x15 s n count, run_pure]
  rfl

private theorem run_relative_jump (s : Machine) (current next target : Address) (immediate : BitVec 21)
    (atPC : s.regs.get? .PC = some current) (atNext : s.regs.get? .nextPC = some next)
    (destination : current + sign_extend (m := 64) immediate = target)
    (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_JAL immediate (r 0)).run s = .ok (.Retire_Success ()) (put s .nextPC target) := by
  have nr : (get_next_pc ()).run s = .ok next s := run_read s .nextPC next atNext
  have jump : (jump_to (current + sign_extend (m := 64) immediate)).run s =
      .ok (.Retire_Success ()) (put s .nextPC target) := by
    rw [destination]
    exact permit_jump s target aligned compressed
  simp only [execute_JAL, run_bind, run_pure, nr, run_read s .PC current atPC, jump]
  rfl

theorem run_back (s : Machine) (current next : Address)
    (atPC : s.regs.get? .PC = some current) (atNext : s.regs.get? .nextPC = some next)
    (aligned : Sail.BitVec.access (current - 24#64) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_JAL 2097128 (r 0)).run s =
      .ok (.Retire_Success ()) (put s .nextPC (current - 24#64)) := by
  have immediate : sign_extend (m := 64) (2097128 : BitVec 21) = -24#64 := rfl
  have destination : current + sign_extend (m := 64) (2097128 : BitVec 21) = current - 24#64 := by
    rw [immediate, BitVec.sub_eq_add_neg]
  exact run_relative_jump s current next _ 2097128 atPC atNext destination aligned compressed

theorem run_return (s : Machine) (target next : Address)
    (atLink : s.regs.get? .x1 = some target) (atNext : s.regs.get? .nextPC = some next)
    (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (noLandingPad : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (execute_JALR 0 (r 1) (r 0)).run s =
      .ok (.Retire_Success ()) (put s .nextPC target) :=
  run_link_return s target next atLink atNext aligned compressed noLandingPad

end Discv5.Model.PrefixEqual.RISCV64
