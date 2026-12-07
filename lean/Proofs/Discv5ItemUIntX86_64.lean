import Models.Discv5ItemUIntX86_64
import Proofs.Discv5LoadBE
import X86.Theorems

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

namespace Discv5.ItemUInt.X86_64

open X86 Discv5.Baseline

structure Effect (before after : Cpu) (regs : Regs) (ip : Address) : Prop where
  regsEq : after.regs = regs
  ipEq : after.rip = ip
  frame : protectedState before = protectedState after

theorem Effect.live {s t : Cpu} {regs : Regs} {ip : Address}
    (e : Effect s t regs ip) (live : s.ms = none) : t.ms = none :=
  (congrArg Cpu.ms e.frame).symm.trans live

theorem Effect.memory {s t : Cpu} {regs : Regs} {ip : Address}
    (e : Effect s t regs ip) : t.mem = s.mem := (congrArg Cpu.mem e.frame).symm

private theorem and_full (v : Address) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes

local macro "simp_machine" h:ident : tactic => `(tactic|
  simp [step, Cpu.stopped, $h:term, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.locked,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.getReg, Cpu.setReg, Cpu.setFlags,
    Cpu.setRip, Cpu.undefBit, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask,
    Flags.logic, Flags.fromResult, Flags.addResult, Flags.subResult, and_full, protectedState, keptRegs])

theorem zero_status (s : Cpu) (live : s.ms = none) :
    Effect s (step instructions[0]! s) {s.regs with rdx := 0} (s.rip + 2#64) := by
  change Effect s (step ⟨.bin .xor .d (.reg .rdx) (.reg .rdx),2⟩ s) _ _
  constructor <;> simp_machine live

theorem zero_value (s : Cpu) (live : s.ms = none) :
    Effect s (step instructions[1]! s) {s.regs with rax := 0} (s.rip + 2#64) := by
  change Effect s (step ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩ s) _ _
  constructor <;> simp_machine live

theorem test_item (s : Cpu) (live : s.ms = none) :
    Effect s (step instructions[2]! s) s.regs (s.rip + 3#64) ∧
      (step instructions[2]! s).flags.zf = (item s == 0#64) := by
  change Effect s (step ⟨.bin .test .q (.reg .rsi) (.reg .rsi),3⟩ s) _ _ ∧
    (step ⟨.bin .test .q (.reg .rsi) (.reg .rsi),3⟩ s).flags.zf = _
  exact ⟨by constructor <;> simp_machine live,by simp_machine live; simp [Value.isZero,Value.trunc,Size.mask,and_full]⟩

theorem test_count (s : Cpu) (live : s.ms = none) :
    Effect s (step instructions[11]! s) s.regs (s.rip + 3#64) ∧
      (step instructions[11]! s).flags.zf = (s.regs.rcx == 0#64) := by
  change Effect s (step ⟨.bin .test .q (.reg .rcx) (.reg .rcx),3⟩ s) _ _ ∧
    (step ⟨.bin .test .q (.reg .rcx) (.reg .rcx),3⟩ s).flags.zf = _
  exact ⟨by constructor <;> simp_machine live,by simp_machine live; simp [Value.isZero,Value.trunc,Size.mask,and_full]⟩

theorem checked_branch (s : Cpu) (live : s.ms = none) (cc : Cc) (d : Address)
    (target : canonical (s.rip + 2#64 + d) = true) :
    Effect s (step ⟨.jcc cc d,2⟩ s) s.regs
      (if cc.eval s.flags then s.rip + 2#64 + d else s.rip + 2#64) := by
  by_cases take : cc.eval s.flags <;> constructor <;>
    simp [step,Cpu.stopped,live,Op.lockIllegal,Cpu.setRip,Cpu.setRipChecked,take,target,protectedState]

theorem compare_kind (s : Cpu) (live : s.ms = none) :
    Effect s (step instructions[4]! s) s.regs (s.rip + 4#64) ∧
      (step instructions[4]! s).flags.zf = (kind s == 1#64) := by
  let i : Instr := ⟨.bin .cmp .q (.mem {base := some .rsi}) (.imm 1),4⟩
  change Effect s (step i s) _ _ ∧ (step i s).flags.zf = _
  constructor
  · unfold i
    constructor <;> simp_machine live <;> simp [Ea.addr,Ea.offset,Regs.get,Flags.sub,Flags.fromResult,protectedState,keptRegs]
  · unfold i
    simp_machine live
    simp [Ea.addr,Ea.offset,Regs.get,Flags.sub,Flags.fromResult,Flags.subResult,Value.isZero,Value.trunc,Size.mask,and_full]
    change (kind s - 1#64 == 0#64) = _
    by_cases h : kind s = 1#64
    · simp [h]
    · have nz : kind s - 1#64 ≠ 0#64 := fun z => h (by rwa [BitVec.sub_eq_iff_eq_add,BitVec.zero_add] at z)
      rw [beq_false_of_ne nz,beq_false_of_ne h]

theorem load_count (s : Cpu) (live : s.ms = none) :
    Effect s (step instructions[6]! s) {s.regs with rcx := length s} (s.rip + 4#64) := by
  change Effect s (step ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi,disp := 16}),4⟩ s) _ _
  constructor <;> simp_machine live <;> simp [Ea.addr,Ea.offset,Regs.get,length,Mem.readSize]

theorem compare_size (s : Cpu) (live : s.ms = none) :
    Effect s (step instructions[7]! s) s.regs (s.rip + 4#64) ∧
      Cc.eval .a (step instructions[7]! s).flags = decide (8 < s.regs.rcx.toNat) := by
  let i : Instr := ⟨.bin .cmp .q (.reg .rcx) (.imm 8),4⟩
  change Effect s (step i s) _ _ ∧ Cc.eval .a (step i s).flags = _
  constructor
  · unfold i
    constructor <;> simp_machine live <;> simp [Flags.sub,Flags.fromResult]
  · unfold i
    simp_machine live
    simp [Cc.eval,Flags.sub,Flags.subCF,Flags.fromResult,Flags.subResult,Value.isZero,
      Value.uval,Value.trunc,Size.mask,and_full]
    let v := s.regs.rcx
    change ((!decide (v.toNat < 8)) && !(v - 8#64 == 0#64)) = decide (8 < v.toNat)
    by_cases h : v = 8#64
    · rw [h]
      decide
    · have nz : v - 8#64 ≠ 0#64 := fun z => h (by rwa [BitVec.sub_eq_iff_eq_add,BitVec.zero_add] at z)
      have notEq : v.toNat ≠ 8 := fun x => h (BitVec.eq_of_toNat_eq x)
      by_cases gt : 8 < v.toNat
      · have lt : ¬v.toNat < 8 := by omega
        simp [gt,lt,nz]
      · have lt : v.toNat < 8 := by omega
        simp [gt,lt,nz]

theorem load_offset (s : Cpu) (live : s.ms = none) :
    Effect s (step instructions[9]! s) {s.regs with r8 := payloadOffset s} (s.rip + 4#64) := by
  change Effect s (step ⟨.mov .q (.reg .r8) (.mem {base := some .rsi,disp := 8}),4⟩ s) _ _
  constructor <;> simp_machine live <;> simp [Ea.addr,Ea.offset,Regs.get,payloadOffset,Mem.readSize]

theorem point_payload (s : Cpu) (live : s.ms = none) :
    Effect s (step instructions[10]! s) {s.regs with r8 := scratch s + 9408#64 + s.regs.r8} (s.rip + 8#64) := by
  change Effect s (step ⟨.lea .q .r8 {base := some .rdi,index := some .r8,scale := .s1,disp := 9408},8⟩ s) _ _
  constructor <;> simp_machine live <;>
    simp [Ea.offset,Regs.get,Scale.toVal,scratch,BitVec.add_assoc]
  rw [BitVec.add_comm s.regs.r8 (9408#64)]

theorem compare_first (s : Cpu) (live : s.ms = none) :
    Effect s (step instructions[13]! s) s.regs (s.rip + 4#64) ∧
      (step instructions[13]! s).flags.zf = (s.mem.read s.regs.r8 == 0#8) := by
  let i : Instr := ⟨.bin .cmp .b (.mem {base := some .r8}) (.imm 0),4⟩
  change Effect s (step i s) _ _ ∧ (step i s).flags.zf = _
  constructor
  · unfold i
    constructor <;> simp_machine live <;> simp [Ea.addr,Ea.offset,Regs.get,Flags.sub,Flags.fromResult,protectedState,keptRegs]
  · unfold i
    simp_machine live
    simp [Ea.addr,Ea.offset,Regs.get,Flags.sub,Flags.fromResult,Flags.subResult,Value.isZero,Value.trunc,Size.mask,
      Mem.readSize,Mem.readN]
    let byte := s.mem.read s.regs.r8
    have eq : (byte.setWidth 64) &&& 255#64 = byte.setWidth 64 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_and,BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)]
      change byte.toNat &&& (2^8 - 1) = byte.toNat
      rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt byte.isLt]
    change (((byte.setWidth 64) &&& 255#64 &&& 255#64) == 0#64) = (byte == 0#8)
    rw [BitVec.and_assoc,show (255#64 &&& 255#64) = 255#64 from rfl,eq]
    by_cases h : byte = 0#8
    · simp [byte,h]
    · have nz : byte.setWidth 64 ≠ 0#64 := fun z => h (BitVec.eq_of_toNat_eq (by
        simpa only [BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)] using congrArg BitVec.toNat z))
      exact (beq_false_of_ne nz).trans (beq_false_of_ne h).symm

theorem shift_byte (s : Cpu) (live : s.ms = none) :
    Effect s (step instructions[15]! s) {s.regs with rax := s.regs.rax <<< 8} (s.rip + 4#64) := by
  change Effect s (step ⟨.shift .shl .q (.reg .rax) (.imm8 8),4⟩ s) _ _
  have df (a b : Val) (f g h : Bool) : (Flags.shiftFlags .shl .q a b 8 f g h s.flags).df = s.flags.df := rfl
  constructor <;> simp_machine live <;> simp [Flags.shiftCount,df]

theorem read_byte (s : Cpu) (live : s.ms = none) :
    Effect s (step instructions[16]! s) {s.regs with r9 := (s.mem.read s.regs.r8).zeroExtend 64} (s.rip + 4#64) := by
  change Effect s (step ⟨.movx .zero .d .b .r9 (.mem {base := some .r8}),4⟩ s) _ _
  constructor <;> simp_machine live <;> simp [Ea.addr,Ea.offset,Regs.get,Mem.readSize,Mem.readN,
    BitVec.zeroExtend,BitVec.toNat_setWidth,Value.writeView]
  apply BitVec.eq_of_toNat_eq
  let b := s.mem.read s.regs.r8
  have lim : b.toNat < 256 := b.isLt
  simp only [Value.zext,Value.trunc,Size.mask,BitVec.toNat_and,BitVec.toNat_setWidth]
  change (b.toNat % 2^64 &&& (2^8-1) &&& (2^32-1)) = b.toNat % 2^64
  rw [Nat.mod_eq_of_lt (show b.toNat < 2^64 by omega),Nat.and_two_pow_sub_one_eq_mod,
    Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (show b.toNat < 2^8 by omega),
    Nat.mod_eq_of_lt (show b.toNat < 2^32 by omega)]

theorem combine (s : Cpu) (live : s.ms = none) :
    Effect s (step instructions[17]! s) {s.regs with rax := s.regs.rax ||| s.regs.r9} (s.rip + 3#64) := by
  change Effect s (step ⟨.bin .or .q (.reg .rax) (.reg .r9),3⟩ s) _ _
  constructor <;> simp_machine live

theorem inc_ptr (s : Cpu) (live : s.ms = none) :
    Effect s (step instructions[18]! s) {s.regs with r8 := s.regs.r8 + 1#64} (s.rip + 3#64) := by
  change Effect s (step ⟨.un .inc .q (.reg .r8),3⟩ s) _ _
  have df (v : Val) (f : Flags) : (Flags.inc .q v f).df = f.df := rfl
  constructor <;> simp_machine live <;> simp [df]

theorem dec_count (s : Cpu) (live : s.ms = none) :
    Effect s (step instructions[19]! s) {s.regs with rcx := s.regs.rcx - 1#64} (s.rip + 3#64) ∧
      (step instructions[19]! s).flags.zf = (s.regs.rcx - 1#64 == 0#64) := by
  let i : Instr := ⟨.un .dec .q (.reg .rcx),3⟩
  change Effect s (step i s) _ _ ∧ (step i s).flags.zf = _
  have df (v : Val) (f : Flags) : (Flags.dec .q v f).df = f.df := rfl
  constructor
  · unfold i
    constructor <;> simp_machine live <;> simp [df]
  · unfold i
    simp_machine live
    simp [Flags.dec,Flags.subResult,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,and_full]

theorem success (s : Cpu) (live : s.ms = none) :
    Effect s (step instructions[21]! s) {s.regs with rdx := 1#64} (s.rip + 5#64) := by
  change Effect s (step ⟨.mov .d (.reg .rdx) (.imm 1),5⟩ s) _ _
  constructor <;> simp_machine live

theorem returning (s : Cpu) (live : s.ms = none) (target : canonical (continuation s) = true) :
    Effect s (step instructions[22]! s) {s.regs with rsp := s.regs.rsp + 8#64} (continuation s) := by
  change Effect s (step ⟨.ret,1⟩ s) _ _
  have can : canonical (s.mem.readSize .q s.regs.rsp) = true := target
  rw [step_ret_taken live can]
  exact ⟨rfl,rfl,rfl⟩

end Discv5.ItemUInt.X86_64
