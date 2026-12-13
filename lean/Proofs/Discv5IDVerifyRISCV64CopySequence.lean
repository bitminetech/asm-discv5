import Proofs.Discv5IDVerifyRISCV64CopyProjection

namespace Discv5.IDVerify.RISCV64

open Crypto.RISCV64

structure CopySequence (s domain challenge ephemeral destination : CPU) : Prop where
  domainCursor : domain.reg 10 = (Edge.domain.argumentValues (entryState s)).1 + 27
  domainSaved : CopySaved (entryState s) domain
  domainStack : domain.reg 2 = (entryState s).reg 2
  challengeCursor : challenge.reg 10 = (Edge.challenge.argumentValues domain).1 + 63
  challengeSaved : CopySaved domain challenge
  challengeStack : challenge.reg 2 = domain.reg 2
  ephemeralCursor : ephemeral.reg 10 = (Edge.ephemeral.argumentValues challenge).1 + 33
  ephemeralSaved : CopySaved challenge ephemeral
  ephemeralStack : ephemeral.reg 2 = challenge.reg 2
  destinationCursor : destination.reg 10 = (Edge.destination.argumentValues ephemeral).1 + 32
  destinationSaved : CopySaved ephemeral destination
  destinationStack : destination.reg 2 = ephemeral.reg 2

theorem CopySequence.arguments {s domain challenge ephemeral destination : CPU}
    (ran : CopySequence s domain challenge ephemeral destination) :
    let payload := frameSP s + 112
    (Edge.domain.argumentValues (entryState s)).1 = payload ∧
    (Edge.domain.argumentValues (entryState s)).2.1 = s.pc - 512 ∧
    (Edge.challenge.argumentValues domain).1 = payload + 27 ∧
    (Edge.challenge.argumentValues domain).2.1 = s.reg 11 ∧
    (Edge.ephemeral.argumentValues challenge).1 = payload + 90 ∧
    (Edge.ephemeral.argumentValues challenge).2.1 = s.reg 12 + 160 ∧
    (Edge.destination.argumentValues ephemeral).1 = payload + 123 ∧
    (Edge.destination.argumentValues ephemeral).2.1 = s.reg 13 ∧
    (Edge.digest.argumentValues destination).1 = payload ∧
    (Edge.digest.argumentValues destination).2.1 = 155 ∧
    (Edge.digest.argumentValues destination).2.2.1 = frameSP s + 272 ∧
    (Edge.digest.argumentValues destination).2.2.2 = 0 := by
  have entered := entry_effect s
  have domainStart : (Edge.domain.argumentValues (entryState s)).1 = frameSP s + 112 := by
    simp only [Edge.argumentValues, entered.stack]
  have challengeStart : domain.reg 10 = frameSP s + 112 + 27 :=
    ran.domainCursor.trans (congrArg (· + 27) domainStart)
  have ephemeralStart : challenge.reg 10 = frameSP s + 112 + 90 := by
    rw [ran.challengeCursor]
    change domain.reg 10 + 63 = _
    rw [challengeStart, BitVec.add_assoc (frameSP s + 112)]
    rfl
  have destinationStart : ephemeral.reg 10 = frameSP s + 112 + 123 := by
    rw [ran.ephemeralCursor]
    change challenge.reg 10 + 33 = _
    rw [ephemeralStart, BitVec.add_assoc (frameSP s + 112)]
    rfl
  have stack := ran.destinationStack.trans (ran.ephemeralStack.trans (ran.challengeStack.trans
    (ran.domainStack.trans entered.stack)))
  refine ⟨domainStart, ?_, challengeStart, ran.domainSaved.challenge.trans entered.challenge,
    ephemeralStart, ran.challengeSaved.ephemeral.trans (ran.domainSaved.ephemeral.trans entered.ephemeral),
    destinationStart, ran.ephemeralSaved.destination.trans (ran.challengeSaved.destination.trans
      (ran.domainSaved.destination.trans entered.destination)), ?_, rfl, ?_, rfl⟩
  · change (entryState s).pc - 554 = s.pc - 512
    rw [entered.pc]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  · simp only [Edge.argumentValues, stack]
  · simp only [Edge.argumentValues, stack]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
theorem prologue_abi_registers (s : CPU) :
    (entryState s).reg 3 = s.reg 3 ∧ (entryState s).reg 4 = s.reg 4 := by
  simp (config := {decide := true}) [entryState, prefixOps, savedRegs, Instruction.step, CPU.advance,
    CPU.put, CPU.reg, CPU.write]

theorem CopySequence.abi_registers {s domain challenge ephemeral destination : CPU}
    (ran : CopySequence s domain challenge ephemeral destination) :
    destination.reg 3 = s.reg 3 ∧ destination.reg 4 = s.reg 4 := by
  obtain ⟨gp, tp⟩ := prologue_abi_registers s
  exact ⟨ran.destinationSaved.gp.trans (ran.ephemeralSaved.gp.trans (ran.challengeSaved.gp.trans
    (ran.domainSaved.gp.trans gp))), ran.destinationSaved.tp.trans (ran.ephemeralSaved.tp.trans
    (ran.challengeSaved.tp.trans (ran.domainSaved.tp.trans tp)))⟩


end Discv5.IDVerify.RISCV64
