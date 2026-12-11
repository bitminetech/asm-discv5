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

end Discv5.ChallengeNew.ARM64
