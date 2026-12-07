import Proofs.Discv5PrefixEqualARM64
import Models.Discv5PrefixEqualARM64Trace

namespace Discv5.Model.PrefixEqual.ARM64

open Arm64

def clear (s : State) : Prop := (s.regs.read 6#5).truncate 32 = 0#32

def bits (s : State) : Nat := (s.regs.read 2#5).toNat

structure Iteration (s next : State) : Prop where
  frameEq : Preserves s next
  pc : next.pc = s.pc
  left : next.regs.read 0#5 = s.regs.read 0#5 + 1#64
  right : next.regs.read 1#5 = s.regs.read 1#5 + 1#64
  bits : bits next = bits s - 8
  clearIff : clear next ↔
    clear s ∧ s.mem.read8 (s.regs.read 0#5) = s.mem.read8 (s.regs.read 1#5)

private theorem byte_extend_eq {a b : BitVec 8} : a.setWidth 32 = b.setWidth 32 ↔ a = b := by
  constructor
  · intro h
    have p := congrArg (BitVec.setWidth 8) h
    change (a.setWidth 32).setWidth 8 = (b.setWidth 32).setWidth 8 at p
    rw [BitVec.setWidth_setWidth (by decide), BitVec.setWidth_setWidth (by decide)] at p
    exact p
  · exact congrArg (BitVec.setWidth 32)

theorem round_effect (s : State)
    (full : 8 ≤ bits s)
    (readA : s.mem.canRead (s.regs.read 0#5) 1 = true)
    (readB : s.mem.canRead (s.regs.read 1#5) 1 = true) :
    Iteration s (execute body (execute guard s)) := by
  have enough : ¬ (s.readReg64 (.gpr 2)).ult 8#64 = true := by
    change ¬ (s.regs.read 2#5).ult 8#64 = true
    simpa [BitVec.ult, bits] using full
  have dec : (s.regs.read 2#5 - 8#64).toNat = bits s - 8 := by
    rw [BitVec.toNat_sub_of_le]
    · rfl
    · exact full
  rw [guard_effect, if_neg enough, body_effect (checked s).advancePC readA readB]
  refine ⟨⟨rfl, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro i h₀ h₁ h₂ h₃ h₄ _ h₆
    simp [checked, State.advancePC, State.setPState, RegFile.read, RegFile.write,
      h₀, h₁, h₂, h₃, h₄, h₆]
  · simp [checked, State.advancePC, State.setPState, BitVec.add_assoc, BitVec.sub_eq_add_neg]
  · rfl
  · rfl
  · exact dec
  · simp [checked, State.advancePC, State.setPState, RegFile.read, RegFile.write, clear,
      BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff, byte_extend_eq]

theorem Preserves.trans {a b c : State} (ab : Preserves a b) (bc : Preserves b c) :
    Preserves a c where
  ambientEq := bc.ambientEq.trans ab.ambientEq
  registers i h₀ h₁ h₂ h₃ h₄ h₅ h₆ :=
    (bc.registers i h₀ h₁ h₂ h₃ h₄ h₅ h₆).trans (ab.registers i h₀ h₁ h₂ h₃ h₄ h₅ h₆)

theorem Preserves.memory {a b : State} (h : Preserves a b) : b.mem = a.mem :=
  show (ambient b).mem = (ambient a).mem from congrArg State.mem h.ambientEq

theorem Preserves.running {a b : State} (h : Preserves a b) : b.status = a.status :=
  show (ambient b).status = (ambient a).status from congrArg State.status h.ambientEq

theorem Preserves.link {a b : State} (h : Preserves a b) :
    b.regs.read 30#5 = a.regs.read 30#5 :=
  h.registers 30#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

def remainderEqual (s : State) : Prop :=
  bits s = 0 ∨
    s.mem.read8 (s.regs.read 0#5) >>> (8 - bits s) =
      s.mem.read8 (s.regs.read 1#5) >>> (8 - bits s)

theorem guard_less (s : State) (small : bits s < 8) :
    execute guard s = (checked s).setPC (s.pc + 32#64) := by
  have less : (s.readReg64 (.gpr 2)).ult 8#64 = true := by
    change (s.regs.read 2#5).ult 8#64 = true
    simpa [BitVec.ult, bits] using small
  rw [guard_effect, if_pos less]

theorem remainder_update (s : State) (small : bits s < 8)
    (readA : s.mem.canRead (s.regs.read 0#5) 1 = true)
    (readB : s.mem.canRead (s.regs.read 1#5) 1 = true) :
    let next := execute remainderBody s
    Preserves s next ∧ next.pc = s.pc + 28#64 ∧
      (clear next ↔ clear s ∧
        s.mem.read8 (s.regs.read 0#5) >>> (8 - bits s) =
          s.mem.read8 (s.regs.read 1#5) >>> (8 - bits s)) := by
  have shiftNat : (8#64 - s.regs.read 2#5).toNat = 8 - bits s := by
    rw [BitVec.toNat_sub_of_le]
    · rfl
    · have le : bits s ≤ 8 := by omega
      exact le
  have smallShift : 8 - bits s < 2^32 := by omega
  have shift : ((8#64 - s.regs.read 2#5).truncate 32).toNat % 32 = 8 - bits s := by
    rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, shiftNat, Nat.mod_eq_of_lt smallShift, Nat.mod_eq_of_lt (by omega)]
  rw [remainder_effect s readA readB]
  refine ⟨⟨rfl, ?_⟩, rfl, ?_⟩
  · intro i _ _ _ h₃ h₄ h₅ h₆
    simp [RegFile.read, RegFile.write, h₃, h₄, h₅, h₆]
  · let a := s.mem.read8 (s.regs.read 0#5)
    let b := s.mem.read8 (s.regs.read 1#5)
    let k := ((8#64 - s.regs.read 2#5).truncate 32).toNat % 32
    change (((s.regs.read 6#5).truncate 32 |||
      ((((a ^^^ b).zeroExtend 64).truncate 32 >>> k).zeroExtend 64).truncate 32).zeroExtend 64).truncate 32 = 0#32 ↔
      (s.regs.read 6#5).truncate 32 = 0#32 ∧
      a >>> (8 - bits s) = b >>> (8 - bits s)
    have kEq : k = 8 - bits s := shift
    rw [kEq]
    simp only [BitVec.truncate_eq_setWidth,
      BitVec.setWidth_setWidth (by decide : ¬ (64 < 32 ∧ 64 < 32)),
      BitVec.setWidth_setWidth (by decide : ¬ (64 < 8 ∧ 64 < 32)),
      BitVec.setWidth_eq, BitVec.or_eq_zero_iff, shift_xor_eq_zero]


theorem finish_frame (s : State) : Preserves s (execute finish s) := by
  refine ⟨rfl, ?_⟩
  intro i h₀ _ _ _ _ _ _
  simp [finish, execute, execInstWithSvc, State.readReg, State.readReg64,
    State.readReg32, State.writeReg, State.writeReg64, State.setPC, State.advancePC,
    State.setPState, RegFile.write, RegFile.read, evalAddSub, h₀]

end Discv5.Model.PrefixEqual.ARM64
