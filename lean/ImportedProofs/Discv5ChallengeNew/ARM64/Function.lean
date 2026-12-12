import ImportedProofs.Discv5ChallengeNew.ARM64.Readback
import ImportedProofs.Discv5ChallengeNewReference

namespace Discv5.ChallengeNew.ARM64
open Arm64 Crypto.ARM64.Imported
set_option maxRecDepth 14000
set_option maxHeartbeats 4400000

theorem BytesAt.split {m : Memory} {base : Word} {a b : List Byte}
    (bytes : BytesAt m base (a ++ b)) :
    BytesAt m base a ∧ BytesAt m (base + BitVec.ofNat 64 a.length) b := by
  constructor
  · intro i hi
    have bound : i < (a ++ b).length := by rw [List.length_append]; omega
    rw [bytes i bound, getElem!_pos (a++b) i bound, List.getElem_append_left hi, getElem!_pos a i hi]
  · intro i hi
    have bound : a.length + i < (a ++ b).length := by rw [List.length_append]; omega
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, bytes _ bound,
      getElem!_pos (a++b) (a.length+i) bound,
      List.getElem_append_right (by omega), getElem!_pos b i hi]
    simp only [Nat.add_sub_cancel_left]

theorem subfield {m : Memory} {base : Word} {a b : List Byte} (bytes : BytesAt m base (a ++ b)) :
    BytesAt m (base + BitVec.ofNat 64 a.length) b := bytes.split.2

theorem serial_functional {s t : State} {trace : List InstructionObservation} {sha calls}
    (entry : Entry s sha calls) (stage : CallStages s t trace) : Functional s t := by
  obtain ⟨bytes, counter⟩ := serial_bytes entry stage
  obtain ⟨record, clear⟩ := bytes.split
  obtain ⟨addresses, sent⟩ := record.split
  obtain ⟨src, endpoint⟩ := addresses.split
  have nSrc : (savedId s).length = 32 := Copy.ARM64.readBytes_length _ _ _
  have nEndpoint : (savedEndpoint s).length = 32 := Copy.ARM64.readBytes_length _ _ _
  have nTime : (savedTime s).length = 8 := rfl
  have nAddresses : (savedId s ++ savedEndpoint s).length = 64 := by
    rw [List.length_append, nSrc, nEndpoint]
  have nRecord : (savedId s ++ savedEndpoint s ++ savedTime s).length = 72 := by
    rw [List.length_append, nAddresses, nTime]
  rw [nSrc] at endpoint
  rw [nAddresses] at sent
  rw [nRecord] at clear
  have srcRef := bytesAt_readBytes s.mem (senderAddress s) 32
  have epRef := bytesAt_readBytes s.mem (endpointAddress s) 32
  refine ⟨?_, ?_, ?_, clear, counter⟩
  · intro i
    exact (src i.val (nSrc.symm ▸ i.isLt)).trans (srcRef i.val (nSrc.symm ▸ i.isLt)).symm
  · intro i
    exact (endpoint i.val (nEndpoint.symm ▸ i.isLt)).trans (epRef i.val (nEndpoint.symm ▸ i.isLt)).symm
  · have written := sent.to_copy
    rw [nTime] at written
    rw [Discv5.Bucket.ARM64.read64_bytes]
    change Discv5.Bucket.ARM64.packed
      (Copy.ARM64.readBytes t.mem (challenge s + 64#64) 8) = ((input s).clock + 1#64)
    rw [written]
    exact Discv5.Bucket.ARM64.packed_wordBytes _

theorem serial_packet {s t : State} {trace : List InstructionObservation} {sha calls}
    (entry : Entry s sha calls) (stage : CallStages s t trace) :
    packetBytes (packet (input s)) = .ok (t.mem.readBytes (clearAddress s) 63) := by
  have all := (serial_bytes entry stage).1.split.2
  have length : (savedId s ++ savedEndpoint s ++ savedTime s).length = 72 := by
    simp only [List.length_append, savedId, savedEndpoint, Copy.ARM64.readBytes_length]
    rfl
  rw [length] at all
  have data := all.to_copy
  have clearLen : (reference (input s)).clear.length = 63 := clearBytes_length _ _ _ _
  rw [clearLen] at data
  rw [packet_agrees, reads_equal, clearAddress, data]

theorem serial_disclosure {s u t v : State} {left right : List InstructionObservation}
    {sha calls} (a : Entry s sha calls) (b : Entry u sha calls)
    (l : CallStages s t left) (r : CallStages u v right)
    (same : SameDisclosedFields (input s) (input u)) :
    (∀ i : Fin 32, t.mem.read8 (challenge s + BitVec.ofNat 64 i.val) =
      v.mem.read8 (challenge u + BitVec.ofNat 64 i.val)) ∧
    (∀ i : Fin 32, t.mem.read8 (challenge s + 32#64 + BitVec.ofNat 64 i.val) =
      v.mem.read8 (challenge u + 32#64 + BitVec.ofNat 64 i.val)) ∧
    t.mem.read64 (sentAddress s) = v.mem.read64 (sentAddress u) ∧
    (∀ i < 63, t.mem.read8 (clearAddress s + BitVec.ofNat 64 i) =
      v.mem.read8 (clearAddress u + BitVec.ofNat 64 i)) ∧
    t.mem.read64 (counterAddress s) = v.mem.read64 (counterAddress u) := by
  obtain ⟨senderL, endpointL, timeL, clearL, counterL⟩ := serial_functional a l
  obtain ⟨senderR, endpointR, timeR, clearR, counterR⟩ := serial_functional b r
  have result := reference_disclosure same
  have clear := congrArg Output.clear result
  have length : ∀ i : Input, (reference i).clear.length = 63 := fun i => clearBytes_length _ _ _ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (senderL i).trans ((congrFun same.sender i).trans (senderR i).symm)
  · intro i
    exact (endpointL i).trans ((congrFun same.endpoint i).trans (endpointR i).symm)
  · exact timeL.trans ((congrArg Output.sent result).trans timeR.symm)
  · intro i bound
    rw [clearL i (length _ ▸ bound), clearR i (length _ ▸ bound), clear]
  · exact counterL.trans ((congrArg Output.randomCounter result).trans counterR.symm)

end Discv5.ChallengeNew.ARM64
