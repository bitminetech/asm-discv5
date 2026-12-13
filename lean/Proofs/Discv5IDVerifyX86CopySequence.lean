import Proofs.Discv5IDVerifyX86CopyBytes
import Proofs.Discv5IDVerifyX86Arguments

namespace Discv5.IDVerify.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)

theorem CopyResult.saved {part : Piece} {base : Val} {s out : Cpu}
    (result : CopyResult part base s out) (r : GPR)
    (keep : r = .rbx ∨ r = .rbp ∨ r = .r12 ∨ r = .r13 ∨ r = .r14 ∨ r = .r15) :
    out.regs.get r = s.regs.get r := by
  have same := congrArg (fun cpu : Cpu => cpu.regs.get r) result.retained
  rcases keep with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact same

structure CopySequence (base : Val) (s domain challenge ephemeral destination : Cpu) : Prop where
  domainResult : CopyResult .domain base (execute entry s) domain
  challengeResult : CopyResult .challenge base (execute (copySetup .challenge) domain) challenge
  ephemeralResult : CopyResult .ephemeral base (execute (copySetup .ephemeral) challenge) ephemeral
  destinationResult : CopyResult .destination base (execute (copySetup .destination) ephemeral) destination

theorem CopySequence.arguments {base : Val} {s domain challenge ephemeral destination : Cpu}
    (ran : CopySequence base s domain challenge ephemeral destination) (live : s.ms = none) :
    let payload := s.regs.get .rsp - 248#64
    let ch := execute (copySetup .challenge) domain
    let eph := execute (copySetup .ephemeral) challenge
    let dest := execute (copySetup .destination) ephemeral
    ch.regs.get .rdi = payload + 27#64 ∧ ch.regs.get .rsi = s.regs.get .rsi ∧ ch.regs.get .rdx = 63 ∧
    eph.regs.get .rdi = payload + 90#64 ∧ eph.regs.get .rsi = s.regs.get .rdx + 160#64 ∧
      eph.regs.get .rdx = 33 ∧
    dest.regs.get .rdi = payload + 123#64 ∧ dest.regs.get .rsi = s.regs.get .rcx ∧ dest.regs.get .rdx = 32 ∧
    destination.regs.get .rsp = payload ∧ destination.regs.get .rbx = s.regs.get .rdi ∧
    destination.regs.get .rbp = s.regs.get .rdx ∧ destination.regs.get .r15 = s.regs.get .r8 := by
  have entered := entry_effect s live
  have ch := copy_setup_effect .challenge domain ran.domainResult.live
  have eph := copy_setup_effect .ephemeral challenge ran.challengeResult.live
  have dest := copy_setup_effect .destination ephemeral ran.ephemeralResult.live
  have chAddress := ch.destination.trans ran.domainResult.endPointer
  change _ = (execute entry s).regs.get .rdi + (execute entry s).regs.get .rdx at chAddress
  rw [entered.payload, entered.count] at chAddress
  have ephAddress := eph.destination.trans ran.challengeResult.endPointer
  change _ = (execute (copySetup .challenge) domain).regs.get .rdi +
    (execute (copySetup .challenge) domain).regs.get .rdx at ephAddress
  rw [chAddress, ch.size, BitVec.add_assoc] at ephAddress
  have destAddress := dest.destination.trans ran.ephemeralResult.endPointer
  change _ = (execute (copySetup .ephemeral) challenge).regs.get .rdi +
    (execute (copySetup .ephemeral) challenge).regs.get .rdx at destAddress
  rw [ephAddress, eph.size, BitVec.add_assoc] at destAddress
  have saved (r : GPR) (keep : r = .rbx ∨ r = .rbp ∨ r = .r12 ∨ r = .r13 ∨ r = .r14 ∨ r = .r15)
      (dr : r ≠ .rdi) (sr : r ≠ .rsi) (size : r ≠ .rdx) :
      destination.regs.get r = (execute entry s).regs.get r :=
    (ran.destinationResult.saved r keep).trans ((dest.retained r dr sr size).trans
      ((ran.ephemeralResult.saved r keep).trans ((eph.retained r dr sr size).trans
        ((ran.challengeResult.saved r keep).trans ((ch.retained r dr sr size).trans
          (ran.domainResult.saved r keep))))))
  have chSource := ch.source.trans ((ran.domainResult.saved .r12 (by decide)).trans entered.challenge)
  have ephSource := eph.source.trans ((ran.challengeResult.saved .r13 (by decide)).trans
    ((ch.retained .r13 (by decide) (by decide) (by decide)).trans
      ((ran.domainResult.saved .r13 (by decide)).trans entered.ephemeral)))
  have destSource := dest.source.trans ((ran.ephemeralResult.saved .r14 (by decide)).trans
    ((eph.retained .r14 (by decide) (by decide) (by decide)).trans
      ((ran.challengeResult.saved .r14 (by decide)).trans
        ((ch.retained .r14 (by decide) (by decide) (by decide)).trans
          ((ran.domainResult.saved .r14 (by decide)).trans entered.destination)))))
  have stack := ran.destinationResult.stack.trans ((dest.retained .rsp (by decide) (by decide) (by decide)).trans
    (ran.ephemeralResult.stack.trans ((eph.retained .rsp (by decide) (by decide) (by decide)).trans
      (ran.challengeResult.stack.trans ((ch.retained .rsp (by decide) (by decide) (by decide)).trans
        (ran.domainResult.stack.trans entered.stack))))))
  exact ⟨chAddress, chSource, ch.size, ephAddress, ephSource, eph.size, destAddress, destSource, dest.size, stack,
    (saved .rbx (by decide) (by decide) (by decide) (by decide)).trans entered.key,
    (saved .rbp (by decide) (by decide) (by decide) (by decide)).trans entered.header,
    (saved .r15 (by decide) (by decide) (by decide) (by decide)).trans entered.output⟩

end Discv5.IDVerify.X86_64
