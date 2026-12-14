import ImportedProofs.Discv5ENRDecode.X86Program
import ImportedProofs.Secp256k1Verify.X86_64.Replay

namespace Discv5.ENRDecode.X86_64

open X86 Crypto.X86_64
open Crypto.ARM64.Imported (DataAccess)

/-- Operations outside the scalar wrapper instruction class. -/
inductive Extra where
  | stride | scale | highest | first | second | pack | offset

def Extra.instr : Extra → Instr
  | .stride => ⟨.shift .shl .q (.reg .rcx) (.imm8 0x5), 4⟩
  | .scale => ⟨.imulr .q .r10 (.reg .r10) (some 0x18), 4⟩
  | .highest => ⟨.bitcnt .bsr .q .rax (.reg .r9), 4⟩
  | .first => ⟨.movx .zero .d .w .rax (.mem { base := some .rsi }), 3⟩
  | .second => ⟨.movx .zero .d .w .rcx (.mem { base := some .r8 }), 4⟩
  | .pack => ⟨.shift .shl .d (.reg .rcx) (.imm8 0x10#8), 3⟩
  | .offset => ⟨.shift .shl .q (.reg .rax) (.imm8 0x5), 4⟩

def Extra.data (s : Cpu) : Extra → List DataAccess
  | .first => [⟨false, s.regs.get .rsi, 2⟩]
  | .second => [⟨false, s.regs.get .r8, 2⟩]
  | _ => []

private theorem load_word (s : Cpu) (m : Mem) (dst src : GPR) (n : Nat) (live : s.ms = none)
    (reads : ReadsAgree [⟨false, s.regs.get src, 2⟩] s.mem m) :
    let i : Instr := ⟨.movx .zero .d .w dst (.mem {base := some src}), n⟩
    (step i s).mem = s.mem ∧ step i {s with mem := m} = {step i s with mem := m} ∧
      platformState (step i s) = platformState s := by
  have observations : ∀ j < 2, m.read (s.regs.get src + BitVec.ofNat 64 j) =
      s.mem.read (s.regs.get src + BitVec.ofNat 64 j) := by
    intro j inside
    exact reads _ ⟨_, List.mem_singleton_self _, rfl, j, inside, rfl⟩
  have contents : m.readSize .w (s.regs.get src) = s.mem.readSize .w (s.regs.get src) :=
    Mem.readN_congr _ _ _ _ observations
  dsimp only
  rw [step_movx_memsrc _ _ _ _ _ (s := {s with mem := m}) live rfl,
      step_movx_memsrc _ _ _ _ _ (s := s) live rfl]
  refine ⟨rfl, ?_, rfl⟩
  simp [Ea.addr, Ea.offset, Cpu.readMem, contents]

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem Extra.effects (e : Extra) (s : Cpu) (m : Mem) (live : s.ms = none)
    (reads : ReadsAgree (e.data s) s.mem m) :
    (step e.instr s).mem = s.mem ∧ step e.instr {s with mem := m} = {step e.instr s with mem := m} ∧
      platformState (step e.instr s) = platformState s := by
  cases e with
  | first => exact load_word s m .rax .rsi 3 live reads
  | second => exact load_word s m .rcx .r8 4 live reads
  | stride | pack | offset =>
    rw [Extra.instr, step_shift_reg_nonzero _ _ _ _ (s := s) live (by decide),
      step_shift_reg_nonzero _ _ _ _ (s := {s with mem := m}) live (by decide)]
    exact ⟨rfl, rfl, rfl⟩
  | scale =>
    rw [Extra.instr, step_imulr _ _ _ _ (s := s) live rfl rfl,
      step_imulr _ _ _ _ (s := {s with mem := m}) live rfl rfl]
    exact ⟨rfl, rfl, rfl⟩
  | highest =>
    simp only [Extra.instr, step, Op.lockIllegal, Op.anyLocked, Op.lockable, Cpu.setReg, Cpu.setRip,
      Cpu.setFlags, Cpu.readOperand, Cpu.undefBit, Cpu.halt, Operand.locked, Bool.false_and,
      Bool.not_false, Option.isSome_none, bitScanStep, Cpu.stopped, live, Cpu.getReg]
    repeat' first | exact ⟨rfl, rfl, rfl⟩ | contradiction | split

end Discv5.ENRDecode.X86_64
