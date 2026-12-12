import Proofs.Discv5ShellSendX86_64MacOSABI
import Models.Discv5ShellSendX86_64MacOSNative

namespace Discv5.ShellSend.X86_64.MacOS

open X86
open Discv5.Bucket.X86_64 (immediate_add)

theorem reply_sign (request : Request) (reply : Completion)
    (valid : reply.Valid .macos request) (length : request.payload.length ≤ 1280) :
    (replyRegister reply).msb = match reply with
      | .accepted _ => false
      | .rejected _ => true := by
  cases reply with
  | accepted n =>
    change (BitVec.ofNat 64 n).msb = false
    rw [BitVec.msb_eq_false_iff_two_mul_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    · change n ≤ request.payload.length at valid
      omega
    · change n ≤ request.payload.length at valid
      omega
  | rejected _ =>
    change (-1#64).msb = true
    decide +kernel

def decideReply (s : Cpu) : Cpu :=
  step (siteInstr ⟨31, by decide⟩) (step (siteInstr ⟨30, by decide⟩) s)

theorem reply_branch (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 19#64) = true) :
    (decideReply s).rip = if s.regs.rax.msb then s.rip + 5 else s.rip + 19 := by
  unfold decideReply
  have testCode : siteInstr ⟨30, by decide⟩ =
      ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ := rfl
  have jumpCode : siteInstr ⟨31, by decide⟩ = ⟨.jcc .ns 14, 2⟩ := rfl
  rw [testCode, jumpCode]
  let u := step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ s
  change (step ⟨.jcc .ns 14, 2⟩ u).rip = _
  have liveTest : u.ms = none := by
    dsimp [u]
    rw [step_test_reg_reg .q .rax .rax live]
    exact live
  rw [step_jcc .ns 14 liveTest]
  · dsimp [u]
    simp only [step_test_reg_reg .q .rax .rax live]
    simp [Cc.eval, Flags.logic, Flags.fromResult,
      Cpu.getReg, Regs.get, Value.trunc_q, BitVec.add_assoc, Value.msb]
    cases h : s.regs.rax.msb <;> simp <;> exact h
  · intro _
    dsimp [u]
    rw [step_test_reg_reg .q .rax .rax live]
    change canonical (s.rip + 3#64 + 2#64 + 14#64) = true
    simpa only [BitVec.add_assoc] using target

def loadError (s : Cpu) : Cpu := step (siteInstr ⟨33, by decide⟩) s

private theorem maskedErrno (bits : BitVec 32) :
    bits.zeroExtend 64 &&& 4294967295#64 = bits.zeroExtend 64 := by
  change bits.setWidth 64 &&& (0xffffffff#32).setWidth 64 = bits.setWidth 64
  rw [← BitVec.setWidth_and]
  change (bits &&& BitVec.allOnes 32).setWidth 64 = bits.setWidth 64
  rw [BitVec.and_allOnes]

theorem errno_load (s : Cpu) (live : s.ms = none) (pointer : Val) (value : UInt32)
    (rax : s.regs.rax = pointer) (readableWord : s.mem.readSize .d pointer = value.toBitVec.zeroExtend 64) :
    (loadError s).regs.r13 = value.toBitVec.zeroExtend 64 ∧
    (loadError s).rip = s.rip + 3 ∧ (loadError s).mem = s.mem := by
  unfold loadError
  have opcode : siteInstr ⟨33, by decide⟩ =
      ⟨.mov .d (.reg .r13) (.mem {base := some .rax}), 3⟩ := rfl
  rw [opcode]
  simp [step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.setRip, Cpu.setReg,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset, Regs.get, Regs.set,
    rax, readableWord, Value.writeView, Value.trunc, Size.mask]
  exact maskedErrno value.toBitVec

theorem release_locals (s v : Cpu) (live : v.ms = none)
    (stack : v.regs.rsp = s.regs.rsp - 184) :
    let u := step (siteInstr ⟨36, by decide⟩) v
    u.regs.rsp = Discv5.Bucket.X86_64.spillAddress s 6 ∧ u.rip = v.rip + 7 ∧ u.mem = v.mem := by
  have opcode : siteInstr ⟨36, by decide⟩ = ⟨.bin .add .q (.reg .rsp) (.imm 136), 7⟩ := rfl
  dsimp only
  rw [opcode, immediate_add v _ _ _ live]
  simp [Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.set, Regs.get, Value.writeView_q, stack,
    Discv5.Bucket.X86_64.spillAddress, BitVec.sub_eq_add_neg, BitVec.add_assoc]

end Discv5.ShellSend.X86_64.MacOS
