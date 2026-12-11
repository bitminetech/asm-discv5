import ImportedProofs.Discv5SendWhoareyouReference
import Proofs.AES128CTR.ARM64WrapperBaseline

namespace Discv5.SendWhoareyou.ARM64

open Crypto.Reference (ByteList aes128CtrRequired aes128Ctr_success)
open Crypto.AES128CTR.ARM64 (WrapperInvocation WrapperResult wrapperSpecification)
open Crypto.HMACSHA256 (EncodedByteList)
open EthLibPacket.Networking.Discv5 (maskingKey)

def Challenge.inputList (challenge : Challenge) : ByteList :=
  ⟨72, 24, ⟨challenge.headerBytes.toArray⟩⟩

def Challenge.outputList (challenge : Challenge) : ByteList :=
  ⟨72, 24, challenge.maskedHeader⟩

private theorem challenge_input_length (challenge : Challenge) :
    (Challenge.inputList challenge).bytes.size = 47 := by
  change challenge.headerBytes.toArray.size = 47
  rw [List.size_toArray, header_size]

theorem input_layout (challenge : Challenge) : (Challenge.inputList challenge).WellFormed := by
  have size := challenge_input_length challenge
  change 24 ≤ 24 ∧ 24 % 8 = 0 ∧ 24 ≤ 72 ∧ (Challenge.inputList challenge).bytes.size ≤ 72 - 24
  rw [size]
  decide

structure MaskCall {base : BitVec 64} (call : WrapperInvocation base) (challenge : Challenge) : Prop where
  key : call.key = maskingKey challenge.peer
  counter : call.counter = challenge.iv
  input : call.input = Challenge.inputList challenge
  capacity : call.capacity = 72

theorem MaskCall.reference {base : BitVec 64} {call : WrapperInvocation base} {challenge : Challenge}
    (prepared : MaskCall call challenge) :
    call.reference = (0, some (Challenge.outputList challenge)) := by
  have room : aes128CtrRequired (Challenge.inputList challenge) ≤ 72 := by
    unfold aes128CtrRequired
    rw [challenge_input_length]
    decide
  obtain ⟨computed, ref, _, capacity, offset, bytes⟩ :=
    aes128Ctr_success (maskingKey challenge.peer) challenge.iv (Challenge.inputList challenge) 72 room
  have same : computed = Challenge.outputList challenge := by
    cases computed
    simp only [Challenge.outputList, ByteList.mk.injEq]
    exact ⟨capacity, offset, bytes⟩
  unfold WrapperInvocation.reference
  rw [prepared.key, prepared.counter, prepared.input, prepared.capacity, ref, same]

theorem MaskCall.run {base : BitVec 64} {call : WrapperInvocation base} {challenge : Challenge}
    (prepared : MaskCall call challenge) (environment : call.Environment) :
    ∃ out events, wrapperSpecification.scheduled call environment events out ∧
      events.length ≤ call.bound ∧ WrapperResult call out ∧
      (∀ event ∈ events, Crypto.Baseline.CallAccess call.scope
        (Crypto.ARM64.Imported.observedAccessEvent event)) ∧
      out.readReg64 .x0 = 0 ∧
      EncodedByteList out.mem (call.cpu.readReg64 .x3) (Challenge.outputList challenge) := by
  obtain ⟨out, events, ran, bound, result, accesses⟩ :=
    Crypto.AES128CTR.ARM64.aes128_ctr.equal.referenceAndSafety call environment
  have status := result.status
  have output := result.output (Challenge.outputList challenge)
  rw [prepared.reference] at status output
  refine ⟨out, events, ran, bound, result, ?_, status, (output rfl).2.2⟩
  intro event present
  exact accesses event present _ (List.mem_singleton.mpr rfl)

end Discv5.SendWhoareyou.ARM64
