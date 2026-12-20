import ImportedProofs.Secp256k1Sign.CopyPayloadRISCV64
import ImportedProofs.Secp256k1Sign.InputsRISCV64
import ImportedProofs.Secp256k1Sign.PayloadRISCV64

namespace Discv5.IDSign.RISCV64

open Crypto.RISCV64
open AES128GHASH.RV64 (octets)
open Discv5.Hash.RISCV64 (hashMessage)

theorem hash_arguments_from_copies {s domain challenge ephemeral destination : CPU}
    (sequence : CopySequence s domain challenge ephemeral destination) (linked : LinkLayout) :
    let child := hashEntry linked (Edge.digest.prepare destination)
    child.reg 10 = frameSP s + 112 ∧ child.reg 11 = 155 ∧ child.reg 12 = frameSP s + 272 ∧
      child.reg 13 = 0 ∧ child.mem = destination.mem := by
  have set := (Edge.digest.arguments_effect destination)
  rw [hashEntry, Edge.entryState]
  have pointer := congrArg Prod.fst set.1
  have length := congrArg (fun values => values.2.1) set.1
  have result := congrArg (fun values => values.2.2.1) set.1
  have selector := congrArg (fun values => values.2.2.2) set.1
  rcases sequence.arguments with ⟨_, _, _, _, _, _, _, _, payload, count, digest, sha⟩
  refine ⟨?_, ?_, ?_, ?_, set.2.2⟩
  · simpa (config := {decide := true}) [CPU.put, CPU.reg] using pointer.trans payload
  · simpa (config := {decide := true}) [CPU.put, CPU.reg] using length.trans count
  · simpa (config := {decide := true}) [CPU.put, CPU.reg] using result.trans digest
  · simpa (config := {decide := true}) [CPU.put, CPU.reg] using selector.trans sha

theorem hash_preimage_from_copies {s domain challenge ephemeral destination : CPU} {observed : Addr → Prop}
    (sequence : CopySequence s domain challenge ephemeral destination) (linked : LinkLayout)
    (retainDomain : octets (entryState s).mem (s.pc - 368) 27 = "discovery v5 identity proof".toUTF8.data.toList)
    (retainChallenge : octets domain.mem (s.reg 11) 63 = octets s.mem (s.reg 11) 63)
    (retainEphemeral : octets challenge.mem (s.reg 12) 33 = octets s.mem (s.reg 12) 33)
    (retainDestination : octets ephemeral.mem (s.reg 13) 32 = octets s.mem (s.reg 13) 32)
    (payloadObserved : ∀ i < 155, observed (frameSP s + 112 + BitVec.ofNat 64 i))
    (domainCopy : PayloadWrite (entryState s) domain observed (frameSP s + 112) (s.pc - 368) 27)
    (challengeCopy : PayloadWrite domain challenge observed (frameSP s + 112 + 27) (s.reg 11) 63)
    (ephemeralCopy : PayloadWrite challenge ephemeral observed (frameSP s + 112 + 90) (s.reg 12) 33)
    (destinationCopy : PayloadWrite ephemeral destination observed (frameSP s + 112 + 123) (s.reg 13) 32) :
    let child := hashEntry linked (Edge.digest.prepare destination)
    (hashMessage child).bytes = (inputs s).preimage ∧ child.reg 13 = 0 := by
  obtain ⟨dst, len, _digest, sha, mem⟩ := hash_arguments_from_copies sequence linked
  obtain ⟨tag, ch, eph, dest⟩ := payload_at_copy_return payloadObserved domainCopy challengeCopy ephemeralCopy destinationCopy
  refine ⟨preimage_at_hash _ _ len ?_ ?_ ?_ ?_, sha⟩
  · rw [dst, mem, tag, retainDomain]
  · rw [dst, mem, caller_challenge_bytes]
    exact ch.trans retainChallenge
  · rw [dst, mem, caller_ephemeral_bytes]
    exact eph.trans retainEphemeral
  · rw [dst, mem, caller_destination_bytes]
    exact dest.trans retainDestination

end Discv5.IDSign.RISCV64
