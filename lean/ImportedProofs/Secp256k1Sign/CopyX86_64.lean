import ImportedProofs.Secp256k1Sign.CallX86_64

namespace Discv5.IDSign.X86_64
open Discv5.IDVerify.X86_64 (PayloadPart copySetup copy_setup_effect digestSetup digest_setup_effect)


open X86
open Crypto.Baseline (Authority)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64 (DataByte)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Discv5.Bucket.X86_64 (read_write_word writeN_outside)

inductive Piece where
  | domain | challenge | ephemeral | destination

def Piece.edge : Piece → Edge
  | .domain => .domain
  | .challenge => .challenge
  | .ephemeral => .ephemeral
  | .destination => .destination

def Piece.next (part : Piece) (base : Val) : Val :=
  base + BitVec.ofNat 64 (part.edge.offset + 5)

theorem Piece.return_slot (part : Piece) (layout : LinkLayout) (base : Val) (s : Cpu) :
    Discv5.Copy.X86_64.continuation (part.edge.enter layout base s) = part.next base := by
  simp only [Discv5.Copy.X86_64.continuation, Edge.enter, Piece.next]
  exact read_write_word _ _ _

structure CopyResult (part : Piece) (base : Val) (s out : Cpu) : Prop where
  pc : out.rip = part.next base
  stack : out.regs.rsp = s.regs.rsp
  endPointer : out.regs.rax = s.regs.rdi + s.regs.rdx
  retained : Discv5.Copy.X86_64.kept out = Discv5.Copy.X86_64.kept s
  copied : Discv5.Copy.X86_64.readBytes out.mem s.regs.rdi s.regs.rdx.toNat =
    Discv5.Copy.X86_64.readBytes s.mem s.regs.rsi s.regs.rdx.toNat
  live : out.ms = none
  forward : out.flags.df = false

open AES128GHASH.RV64 (octets)
open Crypto.X86_64 (byteView)
open Discv5.IDVerify.X86_64 (octets_readBytes)

theorem CopyResult.octets {part : Piece} {base : Val} {s out : Cpu} (done : CopyResult part base s out) :
    octets (byteView out.mem) (s.regs.get .rdi) (s.regs.get .rdx).toNat =
      octets (byteView s.mem) (s.regs.get .rsi) (s.regs.get .rdx).toNat := by
  rw [octets_readBytes, octets_readBytes]
  exact congrArg (List.map UInt8.ofBitVec) done.copied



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
    eph.regs.get .rdi = payload + 90#64 ∧ eph.regs.get .rsi = s.regs.get .rdx ∧
      eph.regs.get .rdx = 33 ∧
    dest.regs.get .rdi = payload + 123#64 ∧ dest.regs.get .rsi = s.regs.get .rcx ∧ dest.regs.get .rdx = 32 ∧
    destination.regs.get .rsp = payload ∧ destination.regs.get .rbx = s.regs.get .rdi ∧
    destination.regs.get .r15 = s.regs.get .r8 := by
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
    (saved .r15 (by decide) (by decide) (by decide) (by decide)).trans entered.output⟩

end Discv5.IDSign.X86_64
