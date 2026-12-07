import Models.Discv5RLPUIntX86_64
import Proofs.Discv5RLPUInt
import Proofs.Discv5StoreBE

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

namespace Discv5.RLPUInt.X86_64

open X86 Discv5.Baseline

structure Effect (before after : Cpu) (regs : Regs) (ip : Address) (mem : Mem) : Prop where
  regsEq : after.regs = regs
  ipEq : after.rip = ip
  memory : after.mem = mem
  frame : protectedState before = protectedState after

theorem Effect.live {a b : Cpu} {regs : Regs} {ip : Address} {m : Mem}
    (effect : Effect a b regs ip m) (running : a.ms = none) : b.ms = none :=
  (congrArg Cpu.ms effect.frame).symm.trans running

private theorem and_full (v : Address) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes

local macro "simp_machine" h:ident : tactic => `(tactic|
  simp [step, Cpu.stopped, $h:term, Op.lockIllegal, wellFormed2, Operand.isMem,
    Operand.locked, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.getReg, Cpu.setReg,
    Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Regs.get, Regs.set, Value.trunc, Value.writeView,
    Size.mask, Flags.logic, Flags.fromResult, Flags.addResult, Flags.subResult, and_full,
    protectedState, keptRegs])

theorem test_zero (s : Cpu) (live : s.ms = none) :
    Effect s (step instructions[0]! s) s.regs (s.rip + 3) s.mem ∧
      (step instructions[0]! s).flags.zf = (s.regs.rsi == 0#64) := by
  change Effect s (step ⟨.bin .test .q (.reg .rsi) (.reg .rsi), 3⟩ s) _ _ _ ∧
    (step ⟨.bin .test .q (.reg .rsi) (.reg .rsi), 3⟩ s).flags.zf = _
  exact ⟨by constructor <;> simp_machine live, by simp_machine live; simp [Value.isZero, Value.trunc, Size.mask, and_full]⟩

theorem nonzero_branch (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 10#64) = true) :
    Effect s (step instructions[1]! s) s.regs (if s.flags.zf then s.rip + 2 else s.rip + 10) s.mem := by
  change Effect s (step ⟨.jcc .ne 8, 2⟩ s) _ _ _
  by_cases zf : s.flags.zf <;> constructor <;>
    simp [step, Cpu.stopped, live, Op.lockIllegal, Cc.eval, Cpu.setRip, Cpu.setRipChecked,
      target, zf, BitVec.add_assoc, protectedState, keptRegs]

theorem compare (s : Cpu) (live : s.ms = none) :
    Effect s (step instructions[5]! s) s.regs (s.rip + 7) s.mem ∧
      (step instructions[5]! s).flags.cf = decide (s.regs.rsi.toNat < 128) := by
  change Effect s (step ⟨.bin .cmp .q (.reg .rsi) (.imm 128), 7⟩ s) _ _ _ ∧
    (step ⟨.bin .cmp .q (.reg .rsi) (.imm 128), 7⟩ s).flags.cf = _
  constructor
  · constructor <;> simp_machine live <;> simp [Flags.sub, Flags.fromResult]
  · simp_machine live
    simp [Flags.sub, Flags.subCF, Flags.fromResult, Value.uval, Value.trunc, Size.mask, and_full]

theorem branch_long (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 10#64) = true) :
    Effect s (step instructions[6]! s) s.regs (if s.flags.cf then s.rip + 2 else s.rip + 10) s.mem := by
  change Effect s (step ⟨.jcc .ae 8, 2⟩ s) _ _ _
  by_cases cf : s.flags.cf <;> constructor <;>
    simp [step, Cpu.stopped, live, Op.lockIllegal, Cc.eval, Cpu.setRip, Cpu.setRipChecked,
      target, cf, BitVec.add_assoc, protectedState, keptRegs]

theorem store_zero (s : Cpu) (live : s.ms = none) :
    Effect s (step instructions[2]! s) s.regs (s.rip + 3) (s.mem.write s.regs.rdi 0x80#8) := by
  change Effect s (step ⟨.mov .b outputOperand (.imm 128), 3⟩ s) _ _ _
  constructor <;> simp_machine live <;>
    simp [outputOperand, Cpu.writeMem, Ea.addr, Ea.offset, Mem.writeSize, Mem.writeN, protectedState,
      keptRegs, Regs.get, live]

theorem store (s : Cpu) (live : s.ms = none) (r : GPR) (width : Nat) :
    let i : Instr := ⟨.mov .b outputOperand (.reg r), width⟩
    Effect s (step i s) s.regs (s.rip + BitVec.ofNat 64 width) (s.mem.write s.regs.rdi ((s.regs.get r).setWidth 8)) := by
  have low (v : BitVec 64) : (v &&& 255#64).setWidth 8 = v.setWidth 8 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_and]
    change (v.toNat &&& (2 ^ 8 - 1)) % 2 ^ 8 = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
  constructor <;> simp_machine live <;>
    simp [outputOperand, Cpu.writeMem, Ea.addr, Ea.offset, Mem.writeSize, Mem.writeN, low, protectedState, keptRegs, Regs.get, live]

theorem short_pointer (s : Cpu) (live : s.ms = none) :
    Effect s (step ⟨.lea .q .rax {base := some .rdi, disp := 1}, 4⟩ s) {s.regs with rax := s.regs.rdi + 1} (s.rip + 4) s.mem := by
  change Effect s (step ⟨.lea .q .rax {base := some .rdi, disp := 1}, 4⟩ s) _ _ _
  constructor <;> simp_machine live <;> simp [Ea.offset, Regs.get]

theorem return_step (s : Cpu) (live : s.ms = none) (target : canonical (continuation s) = true) :
    Effect s (step ⟨.ret, 1⟩ s) {s.regs with rsp := s.regs.rsp + 8} (continuation s) s.mem := by
  have canonicalTarget : canonical (s.mem.readSize .q s.regs.rsp) = true := target
  constructor <;>
    simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setReg, Cpu.readMem, Regs.get, Regs.set,
      canonicalTarget, Value.writeView, continuation, protectedState, keptRegs]

open Discv5.LogDistance (bitLength bitLengthUpTo bitLength_bound bitLength_zero_iff)

private theorem bitLength_bsr (value : BitVec 64) (nonzero : value ≠ 0#64) :
    Value.bitScanReverse .q value = bitLength value - 1 := by
  have leading (n : Nat) : Value.clzN value n = n - bitLengthUpTo value n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [Value.clzN, bitLengthUpTo]
      split
      · omega
      · have := bitLength_bound value n
        omega
  have positive : bitLength value ≠ 0 := fun h => nonzero ((bitLength_zero_iff value).mp h)
  have bounded : bitLength value ≤ 64 := bitLength_bound value 64
  change 64 - 1 - Value.clzN (value &&& 18446744073709551615#64) 64 = _
  rw [and_full, leading]
  change 64 - 1 - (64 - bitLength value) = _
  omega

theorem bit_scan (s : Cpu) (live : s.ms = none) (hit : s.regs.rsi ≠ 0#64) :
    Effect s (step instructions[10]! s)
      {s.regs with rcx := BitVec.ofNat 64 (bitLength s.regs.rsi - 1)} (s.rip + 4) s.mem := by
  change Effect s (step ⟨.bitcnt .bsr .q .rcx (.reg .rsi), 4⟩ s) _ _ _
  constructor <;> simp_machine live <;>
    simp [bitScanStep, bitcntEncodable, show (Size.q != Size.b) = true from rfl, Cpu.undefBit, Cpu.setFlags, Cpu.setReg, Cpu.setRip,
      Regs.set, Flags.bitScan, Value.isZero, Value.trunc, Size.mask, and_full, hit, bitLength_bsr,
      Value.writeView, protectedState, keptRegs, live]


theorem width_sum (s : Cpu) (live : s.ms = none) :
    Effect s (step instructions[11]! s) {s.regs with r8 := s.regs.rcx + 8} (s.rip + 4) s.mem := by
  change Effect s (step ⟨.lea .q .r8 {base := some .rcx, disp := 8}, 4⟩ s) _ _ _
  constructor <;> simp_machine live <;> simp [Ea.offset, Regs.get]

theorem width_shift (s : Cpu) (live : s.ms = none) :
    Effect s (step instructions[12]! s) {s.regs with r8 := s.regs.r8 >>> 3} (s.rip + 4) s.mem := by
  change Effect s (step ⟨.shift .shr .q (.reg .r8) (.imm8 3), 4⟩ s) _ _ _
  have df (a b : Val) (f g h : Bool) :
      (Flags.shiftFlags .shr .q a b 3 f g h s.flags).df = s.flags.df := rfl
  constructor <;> simp_machine live <;> simp [Flags.shiftCount, df]

theorem long_tag (s : Cpu) (live : s.ms = none) :
    Effect s (step instructions[13]! s) {s.regs with rax := (s.regs.r8 + 128#64) &&& 4294967295#64}
      (s.rip + 7) s.mem := by
  change Effect s (step ⟨.lea .d .rax {base := some .r8, disp := 128}, 7⟩ s) _ _ _
  constructor <;> simp_machine live <;> simp [Ea.offset, Regs.get]

theorem increment (s : Cpu) (live : s.ms = none) :
    Effect s (step ⟨.un .inc .q (.reg .rdi), 3⟩ s) {s.regs with rdi := s.regs.rdi + 1} (s.rip + 3) s.mem := by
  have df (v : Val) (f : Flags) : (Flags.inc .q v f).df = f.df := rfl
  constructor <;> simp_machine live <;> simp [df]

theorem initial_count (s : Cpu) (live : s.ms = none) :
    Effect s (step instructions[16]! s) {s.regs with rcx := s.regs.r8 * 8} (s.rip + 8) s.mem := by
  change Effect s (step ⟨.lea .q .rcx {index := some .r8, scale := .s8}, 8⟩ s) _ _ _
  constructor <;> simp_machine live <;> simp [Ea.offset, Regs.get, Scale.toVal]

theorem decrement (s : Cpu) (live : s.ms = none) :
    Effect s (step instructions[17]! s) {s.regs with rcx := s.regs.rcx - 8} (s.rip + 4) s.mem := by
  change Effect s (step ⟨.bin .sub .q (.reg .rcx) (.imm 8), 4⟩ s) _ _ _
  constructor <;> simp_machine live <;> simp [Flags.sub, Flags.fromResult]

theorem move_length (s : Cpu) (live : s.ms = none) :
    Effect s (step instructions[18]! s) {s.regs with rax := s.regs.rsi} (s.rip + 3) s.mem := by
  change Effect s (step ⟨.mov .q (.reg .rax) (.reg .rsi), 3⟩ s) _ _ _
  constructor <;> simp_machine live

theorem shift_data (s : Cpu) (live : s.ms = none) :
    Effect s (step instructions[19]! s) {s.regs with rax := s.regs.rax >>> (s.regs.rcx.toNat % 64)}
      (s.rip + 3) s.mem := by
  change Effect s (step ⟨.shift .shr .q (.reg .rax) .cl, 3⟩ s) _ _ _
  have mask (v : Nat) : (v % 256 &&& 255) % 64 = v % 64 := by
    change (v % 2^8 &&& (2^8-1)) % 64 = v % 64
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod, Nat.mod_mod_of_dvd _ (by decide : 64 ∣ 2^8)]
  have df (a b : Val) (n : Nat) (f g h : Bool) :
      (Flags.shiftFlags .shr .q a b n f g h s.flags).df = s.flags.df := rfl
  by_cases zero : s.regs.rcx.toNat % 64 = 0 <;> constructor <;>
    simp [step, Cpu.stopped, Op.lockIllegal, live, Cpu.readOperand, Cpu.getReg, Regs.get,
      Value.trunc, Size.mask, and_full, Flags.shiftCount, mask, zero, Cpu.writeOperand,
      Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Regs.set, Value.writeView, protectedState,
      keptRegs, df]

theorem test (s : Cpu) (live : s.ms = none) :
    Effect s (step instructions[22]! s) s.regs (s.rip + 3) s.mem ∧
      (step instructions[22]! s).flags.zf = (s.regs.rcx == 0#64) := by
  change Effect s (step ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩ s) _ _ _ ∧
    (step ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩ s).flags.zf = _
  exact ⟨by constructor <;> simp_machine live, by simp_machine live; simp [Value.isZero, Value.trunc, Size.mask, and_full]⟩

theorem branch_back (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 18446744073709551598#64) = true) :
    Effect s (step instructions[23]! s) s.regs
      (if s.flags.zf then s.rip + 2 else s.rip + 18446744073709551598#64) s.mem := by
  change Effect s (step ⟨.jcc .ne (-20), 2⟩ s) _ _ _
  by_cases zf : s.flags.zf <;> constructor <;>
    simp [step, Cpu.stopped, live, Op.lockIllegal, Cc.eval, Cpu.setRip, Cpu.setRipChecked,
      target, zf, BitVec.add_assoc, protectedState, keptRegs]

theorem final_pointer (s : Cpu) (live : s.ms = none) :
    Effect s (step instructions[24]! s) {s.regs with rax := s.regs.rdi} (s.rip + 3) s.mem := by
  change Effect s (step ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩ s) _ _ _
  constructor <;> simp_machine live

end Discv5.RLPUInt.X86_64
