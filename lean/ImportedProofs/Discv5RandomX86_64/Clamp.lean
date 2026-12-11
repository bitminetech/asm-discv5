import ImportedProofs.Discv5RandomX86_64.Stage

namespace Discv5.Random.X86_64
open X86
open Discv5.Reseed.X86_64 (move_step)

set_option maxRecDepth 16384
set_option maxHeartbeats 3600000

def chunk (s : Cpu) : Nat := min (s.regs.get .r12).toNat 32

theorem chunk_lt (s : Cpu) : chunk s < 2^64 := by
  have : chunk s ≤ 32 := Nat.min_le_right _ _
  omega

theorem chunk_word (s : Cpu) :
    (if (s.regs.get .r12).toNat < 32 then s.regs.get .r12 else 32#64) =
      BitVec.ofNat 64 (chunk s) := by
  unfold chunk
  split
  · rw [Nat.min_eq_left (by omega)]
    symm
    apply BitVec.eq_of_toNat_eq
    simp
  · rw [Nat.min_eq_right (by omega)]

theorem load_size (s : Cpu) (live : s.ms = none) :
    X86.step ⟨.mov .d (.reg .rcx) (.imm 32),5⟩ s =
      {s with regs := s.regs.set .rcx 32#64, rip := s.rip + 5#64} := by
  simp [X86.step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Value.writeView, Value.trunc]
  rfl

theorem compare_size (s : Cpu) (live : s.ms = none) :
    X86.step ⟨.bin .cmp .q (.reg .r12) (.reg .rcx),3⟩ s =
      {s with
        flags := Flags.sub .q (s.regs.get .r12) (s.regs.get .rcx) s.flags,
        rip := s.rip + 3#64} := by
  simp [X86.step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg,
    Cpu.setRip, Cpu.setFlags]

theorem choose_size (s : Cpu) (live : s.ms = none) :
    X86.step ⟨.cmov .b .q .rcx (.reg .r12),4⟩ s =
      {s with
        regs := if s.flags.cf then s.regs.set .rcx (s.regs.get .r12) else s.regs,
        rip := s.rip + 4#64} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip,
    Cc.eval, Value.writeView]
  split <;> simp_all
  cases s.regs
  rfl

theorem subtract_size (s : Cpu) (live : s.ms = none) :
    X86.step ⟨.bin .sub .q (.reg .r12) (.reg .rcx),3⟩ s =
      {s with
        flags := Flags.sub .q (s.regs.get .r12) (s.regs.get .rcx) s.flags,
        regs := s.regs.set .r12 (s.regs.get .r12 - s.regs.get .rcx), rip := s.rip + 3#64} := by
  simp [X86.step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.getReg, Cpu.readOperand,
    Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.writeView, Flags.subResult]

def clamped (s : Cpu) : Cpu := run clamp s

theorem clamped_state (s : Cpu) (live : s.ms = none) :
    let t := clamped s
    t.ms = none ∧ t.rip = s.rip + 23#64 ∧ t.mem = s.mem ∧ t.flags.df = s.flags.df ∧
    t.regs.get .rcx = BitVec.ofNat 64 (chunk s) ∧
    t.regs.get .r12 = s.regs.get .r12 - BitVec.ofNat 64 (chunk s) ∧
    t.regs.get .rdi = s.regs.get .rbp ∧ t.regs.get .rsi = stack s + 64#64 ∧
    t.regs.get .rsp = s.regs.get .rsp ∧ t.regs.get .rbx = s.regs.get .rbx ∧
    t.regs.get .r13 = s.regs.get .r13 ∧ t.regs.get .r14 = s.regs.get .r14 ∧
    t.regs.get .r15 = s.regs.get .r15 := by
  have mask (v : Val) : v &&& 0xffffffffffffffff#64 = v := BitVec.and_allOnes
  have cf : (Flags.sub .q (s.regs.get .r12) 32#64 s.flags).cf =
      decide ((s.regs.get .r12).toNat < 32) := by
    simp [Flags.sub, Flags.subCF, Flags.fromResult, Value.uval, Value.trunc, Size.mask, mask]
  change Flags.subCF .q (s.regs.get .r12) 32#64 = _ at cf
  simp only [clamped, run, clamp, List.foldl_cons, List.foldl_nil]
  rw [load_size s live, compare_size _ (by exact live), choose_size _ (by exact live), subtract_size _ (by exact live),
    move_step _ (by exact live), digest_pointer_step _ (by exact live)]
  by_cases small : (s.regs.get .r12).toNat < 32
  · have eq : BitVec.ofNat 64 (chunk s) = s.regs.get .r12 := by simpa [small] using (chunk_word s).symm
    simp [live, Regs.get_set_ne, cf, small, eq, BitVec.add_assoc, stack, Flags.sub, Flags.fromResult]
  · have eq : BitVec.ofNat 64 (chunk s) = 32#64 := by simpa [small] using (chunk_word s).symm
    simp [live, Regs.get_set_ne, cf, small, eq, BitVec.add_assoc, stack, Flags.sub, Flags.fromResult]

theorem chunk_remaining (s : Cpu) (live : s.ms = none) :
    ((clamped s).regs.get .r12).toNat + chunk s = (s.regs.get .r12).toNat := by
  obtain ⟨_,_,_,_,_,left,_⟩ := clamped_state s live
  rw [left, BitVec.toNat_sub_of_le]
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (chunk_lt s)]
    exact Nat.sub_add_cancel (Nat.min_le_left _ _)
  · rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (chunk_lt s)]
    exact Nat.min_le_left _ _

end Discv5.Random.X86_64
