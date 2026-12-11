import ImportedProofs.Discv5SendWhoareyouARM64.CallArguments

namespace Discv5.SendWhoareyou.ARM64

open Arm64
open Discv5.Copy.ARM64 (readBytes readBytes_append Within destination source size)

private theorem prefix_separate (ptr : Address) (p : Address) (prefixBytes : Within ptr 16 p) :
    ¬ Within (ptr + 16#64) 47 p := by
  rintro ⟨j, hj, hit⟩
  obtain ⟨i, hi, first⟩ := prefixBytes
  rw [first, BitVec.add_assoc, ← show BitVec.ofNat 64 16 = 16#64 from rfl, ← BitVec.ofNat_add,
    BitVec.add_right_inj] at hit
  have values := congrArg BitVec.toNat hit
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt (show 16 + j < 2^64 by omega)] at values
  omega

theorem copied_wire {s out : State} {trace : List Discv5.Copy.ARM64.Observation}
    {ptr : Address} {challenge : Challenge}
    (entry : Discv5.Copy.ARM64.Entry s) (ran : Discv5.Copy.ARM64.Completed s out trace)
    (dst : destination s = ptr + 16#64) (len : size s = 47)
    (iv : readBytes s.mem ptr 16 = challenge.iv.toList.map UInt8.toBitVec)
    (masked : readBytes s.mem (source s) 47 = challenge.maskedHeader.data.toList.map UInt8.toBitVec) :
    readBytes out.mem ptr 63 = challenge.wireBytes.data.toList.map UInt8.toBitVec := by
  have checked := _root_.ARM64.discv5_copy.equal
  obtain ⟨_, bytes⟩ := checked.reference s out trace entry ran
  obtain ⟨_, frame, _⟩ := checked.memorySafety s out trace entry ran
  rw [dst, len, Discv5.Copy.reference, masked] at bytes
  have stable : readBytes out.mem ptr 16 = readBytes s.mem ptr 16 := by
    apply readBytes_preserved
    intro p kept
    apply frame
    rw [dst, len]
    exact prefix_separate ptr p kept
  rw [show 63 = 16 + 47 by decide, readBytes_append, stable, iv, bytes]
  simp [Challenge.wireBytes, List.map_append]

theorem enqueue_input (s : State) (challenge : Challenge)
    (wellFormed : challenge.destination.wellFormed)
    (endpoint : ∀ i : Fin 32, s.mem.read8 (s.readReg64 .x1 + BitVec.ofNat 64 i.val) =
      Discv5.SendPacket.endpointBytes challenge.destination challenge.padding i)
    (count : s.mem.read64 (packetList (s.readReg64 .x0) + 16#64) = 63#64)
    (wire : readBytes s.mem (packetList (s.readReg64 .x0) + 24#64) 63 =
      challenge.wireBytes.data.toList.map UInt8.toBitVec) :
    Discv5.SendPacket.ARM64.Inputs s challenge.destination challenge.padding challenge.wireBytes := by
  refine ⟨wellFormed, endpoint, ?_, ?_⟩
  · change challenge.wireBytes.size = (s.mem.read64 (packetList (s.readReg64 .x0) + 16#64)).toNat
    rw [count, wire_size]
    rfl
  · intro i hi
    have h63 : i < 63 := by rwa [wire_size] at hi
    have data := readBytes_value wire i h63
    rw [getElem!_pos challenge.wireBytes.data.toList i (by simpa only [Array.length_toList] using hi),
      Array.getElem_toList] at data
    change s.mem.read8 _ = challenge.wireBytes.data[i].toBitVec at data
    rw [getElem!_pos challenge.wireBytes i hi]
    exact data

theorem enqueue_reference {actual : Nat} {s : State} (challenge : Challenge)
    (entry : Discv5.SendPacket.ARM64.Entry actual s)
    (inputs : Discv5.SendPacket.ARM64.Inputs s challenge.destination challenge.padding challenge.wireBytes) :
    ∃ t trace, Discv5.SendPacket.ARM64.Completed s t trace ∧
      trace.length ≤ Discv5.SendPacket.ARM64.executionBound s ∧
      (match reference (Discv5.Action.ARM64.capacity s) (Discv5.Action.ARM64.used s) challenge with
        | none => ∀ a, ¬ Discv5.SendPacket.ARM64.LocalWrite s a → t.mem.cells a = s.mem.cells a
        | some record => Discv5.SendPacket.ARM64.Published s record t ∧
            ∀ a, ¬ Discv5.SendPacket.ARM64.LocalWrite s a →
              ¬ (Discv5.SendPacket.ARM64.actionBytes s).Contains a →
              ¬ (Discv5.SendPacket.ARM64.usedWord s).Contains a → t.mem.cells a = s.mem.cells a) := by
  obtain ⟨t, trace, ran, bound, result, _⟩ := linked_enqueue entry inputs
  exact ⟨t, trace, ran, bound, by rw [reference_agrees]; exact result⟩

end Discv5.SendWhoareyou.ARM64
