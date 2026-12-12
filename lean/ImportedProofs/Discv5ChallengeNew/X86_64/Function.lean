import ImportedProofs.Discv5ChallengeNew.X86_64.Readback

namespace Discv5.ChallengeNew.X86_64

open X86 Crypto.Baseline

def SlotBytes (s t : Cpu) (off : Nat) (bytes : List Byte) : Prop :=
  ∀ i < bytes.length, slotRead s t (off + i) = bytes[i]!

theorem SlotBytes.append {s t : Cpu} {off : Nat} {left right : List Byte}
    (first : SlotBytes s t off left) (last : SlotBytes s t (off + left.length) right) :
    SlotBytes s t off (left ++ right) := by
  intro i hi
  rw [getElem!_pos (left ++ right) i hi]
  by_cases head : i < left.length
  · rw [List.getElem_append_left head, first i head, getElem!_pos left i head]
  · have j : i - left.length < right.length := by rw [List.length_append] at hi; omega
    rw [List.getElem_append_right (by omega), ← getElem!_pos right (i-left.length) j, ← last (i-left.length) j,
      Nat.add_assoc, Nat.add_sub_of_le (by omega)]

private theorem headerBytes {s t : Cpu} {sha d a} (entry : Entry s sha d a)
    (run : Execution s sha d a t) : SlotBytes s t 94 [0#8, 1#8, 1#8] := by
  have writes := (enter_write entry (nonce_arguments run.protocolPlacement.live run.protocolWork run.protocolEnd).1.stack
    (copyBase s.rip)).append (copy_write entry run.nonceCall run.nonceRun)
  have keep (i : Nat) (h : i < 3) :
      slotRead s t (94 + i) = (executeLinear nonceCopy run.protocol).mem.read
        (challenge s + BitVec.ofNat 64 (94 + i)) := by
    refine ((run.ordered_preservation entry).2.2.2.2.1 (94 + i) (by omega)).trans (writes _ ?_)
    simpa [InRegions] using And.intro (callOutsideSlot entry (by omega : 94 + i < 135))
      (slotOutside entry (off := 97) (width := 12) (by omega : 94 + i < 135) (by decide) (.inl (by omega)))
  intro i h
  have small : i = 0 ∨ i = 1 ∨ i = 2 := by simp at h; omega
  rw [keep i (by simpa using h), header_mem run.protocolPlacement.live run.protocolEnd]
  have d01 : challenge s + 94#64 ≠ challenge s + 95#64 := by bv_omega
  have d02 : challenge s + 94#64 ≠ challenge s + 96#64 := by bv_omega
  have d12 : challenge s + 95#64 ≠ challenge s + 96#64 := by bv_omega
  rcases small with rfl | rfl | rfl <;>
    simp [Mem.writeSize, Mem.writeN, Size.bytes, d01, d02, d12]

private theorem authBytes {s t : Cpu} {sha d a} (entry : Entry s sha d a)
    (run : Execution s sha d a t) : SlotBytes s t 109 [0#8, 24#8] := by
  have writes := (enter_write entry (idNonce_arguments run.noncePlacement.live run.nonceWork run.nonceEnd).1.stack
    (randomBase s.rip)).append (draw_write entry run.idNonceCall run.idNonceRun)
  have keep (i : Nat) (h : i < 2) :
      slotRead s t (109 + i) = (executeLinear secondDraw run.nonce).mem.read
        (challenge s + BitVec.ofNat 64 (109 + i)) := by
    refine ((run.ordered_preservation entry).2.2.2.2.2.1 (109 + i) (by omega)).trans (writes _ ?_)
    have within : 109 + i < 135 := by omega
    simpa [InRegions] using
      ⟨callOutsideSlot entry within, randomOutsideSlot entry within, noCountAtSlot entry within,
        slotOutside entry (off := 111) (width := 16) within (by decide) (.inl (by omega))⟩
  intro i h
  have small : i = 0 ∨ i = 1 := by simp at h; omega
  rw [keep i (by simpa using h), auth_mem run.noncePlacement.live run.nonceEnd]
  have apart : challenge s + 109#64 ≠ challenge s + 110#64 := by bv_omega
  rcases small with rfl | rfl <;>
    simp [Mem.writeSize, Mem.writeN, Size.bytes, apart]

set_option maxHeartbeats 1600000 in
theorem Execution.clear_bytes {s t : Cpu} {sha d a} (entry : Entry s sha d a) (run : Execution s sha d a t) :
    SlotBytes s t 72 (reference (input s)).clear := by
  let first := draw16 (input s).randomKey (input s).randomCounter
  let second := draw16 (input s).randomKey ((input s).randomCounter + 1#64)
  let protocol : List Byte := [0x64#8, 0x69#8, 0x73#8, 0x63#8, 0x76#8, 0x35#8]
  have iv : SlotBytes s t 72 (first.toList.map UInt8.toBitVec) := by
    intro i h
    have inside : i < 16 := by simpa [first] using h
    rw [getElem!_pos (first.toList.map UInt8.toBitVec) i h, List.getElem_map, Vector.getElem_toList]
    simpa [first, draw16] using run.iv_byte entry i inside
  have proto : SlotBytes s t 88 protocol := by
    intro i h
    have inside : i < 6 := h
    have expected : ∀ j : Fin 6, Image.protocol[j.val]! = protocol[j.val]! := by decide +kernel
    exact (run.protocol_byte entry ⟨i, inside⟩).trans (expected ⟨i, inside⟩)
  have nonce : SlotBytes s t 97 ((input s).nonce.toList.map UInt8.toBitVec) := by
    intro i h
    have inside : i < 12 := by simpa using h
    rw [getElem!_pos ((input s).nonce.toList.map UInt8.toBitVec) i h, List.getElem_map, Vector.getElem_toList]
    exact run.nonce_byte entry ⟨i, inside⟩
  have idNonce : SlotBytes s t 111 (second.toList.map UInt8.toBitVec) := by
    intro i h
    have inside : i < 16 := by simpa [second] using h
    rw [getElem!_pos (second.toList.map UInt8.toBitVec) i h, List.getElem_map, Vector.getElem_toList]
    simpa [second, draw16] using run.idNonce_byte entry i inside
  have seq : SlotBytes s t 127 (StoreBE.encode (knownSequence (input s)) 8) := by
    intro i h
    exact run.sequence_byte entry i (by simpa [StoreBE.encode] using h)
  have head : SlotBytes s t 88 (protocol ++ [0#8, 1#8, 1#8]) :=
    proto.append (headerBytes entry run)
  have p1 := iv.append head
  have p2 := p1.append (show SlotBytes s t (72 + ((first.toList.map UInt8.toBitVec) ++
      (protocol ++ [0#8, 1#8, 1#8])).length) ((input s).nonce.toList.map UInt8.toBitVec) by
    simpa [protocol] using nonce)
  have p3 := p2.append (right := [0#8, 24#8]) (by simpa [protocol] using authBytes entry run)
  have p4 := p3.append (right := second.toList.map UInt8.toBitVec) (by simpa [protocol] using idNonce)
  have p5 := p4.append (right := StoreBE.encode (knownSequence (input s)) 8) (by simpa [protocol] using seq)
  simpa [reference, clearBytes, first, second, protocol, List.append_assoc] using p5

theorem Execution.functional {s t : Cpu} {sha d a} (entry : Entry s sha d a)
    (run : Execution s sha d a t) : functional s t := by
  refine ⟨run.sender_byte entry, ?_, run.time_readback entry, ?_, (run.counters entry).2.2⟩
  · intro i
    simpa [slotRead, reference, BitVec.ofNat_add, ← BitVec.add_assoc] using run.endpoint_byte entry i
  · intro i bound
    simpa [slotRead, clearAddress, BitVec.ofNat_add, ← BitVec.add_assoc] using run.clear_bytes entry i bound

end Discv5.ChallengeNew.X86_64
