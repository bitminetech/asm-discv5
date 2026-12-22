import Proofs.Discv5SendPacketARM64Calls

namespace Discv5.SendPacket.ARM64

open Arm64 Discv5.Baseline
open Discv5.Copy.ARM64 (Within readBytes readBytes_length)
open Discv5.Bucket.ARM64 (offset_in read64_write64 write64_outside)

set_option maxRecDepth 5000
set_option maxHeartbeats 700000

theorem span_excludes (a : Address) {i start width : Nat} (small : i < 2^64)
    (fit : start + width ≤ 2^64) (apart : i < start ∨ start + width ≤ i) :
    ¬Within (a + BitVec.ofNat 64 start) width (a + BitVec.ofNat 64 i) := by
  rintro ⟨j, hj, same⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at same
  have eq := congrArg BitVec.toNat ((BitVec.add_right_inj a).mp same)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small,
    Nat.mod_eq_of_lt (show start + j < 2^64 by omega)] at eq
  omega

theorem read_at (m : Memory) (a : Address) (n i : Nat) (within : i < n) :
    (readBytes m a n)[i]'(by rwa [readBytes_length]) = m.read8 (a + BitVec.ofNat 64 i) := by
  induction n generalizing a i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero _]
      rfl
    | succ i =>
      change (readBytes m (a + 1#64) n)[i]'(by rw [readBytes_length]; omega) = m.read8 (a + BitVec.ofNat 64 (i + 1))
      rw [ih _ _ (by omega), BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add,
        Nat.add_comm 1 i]

theorem inside_action {actual : Nat} {s : State} (entry : Entry actual s) (fits : Fits s)
    {offset width : Nat} (extent : offset + width ≤ length (packetLength s)) {a : Address}
    (hit : Within ((actionBytes s).base + BitVec.ofNat 64 offset) width a) : (actionBytes s).Contains a := by
  obtain ⟨j, hj, rfl⟩ := hit
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact offset_in (action_extent_valid entry fits) (by change offset + j < length (packetLength s); omega)

private theorem byte_copied {m n : Memory} {a b : Address} {len i : Nat}
    (within : i < len) (copy : readBytes m a len = readBytes n b len) :
    m.read8 (a + BitVec.ofNat 64 i) = n.read8 (b + BitVec.ofNat 64 i) := by
  have eq := congrArg (fun xs : List (BitVec 8) => xs[i]?) copy
  dsimp only at eq
  rw [List.getElem?_eq_getElem (by rwa [readBytes_length]), List.getElem?_eq_getElem (by rwa [readBytes_length])] at eq
  have read := Option.some.inj eq
  rwa [read_at _ _ _ i within, read_at _ _ _ i within] at read

theorem finish_packet {actual : Nat} {s v w t : State} {bytes : ByteArray} {destination : Discv5.SendPacket.Destination} {padding : Fin 32 → UInt8}
    {idEvents copyEvents : List Discv5.Copy.ARM64.Observation}
    (entry : Entry actual s) (fits : Fits s)
    (out : w.readReg64 (.gpr 22) = (actionBytes s).base)
    (count : w.readReg64 (.gpr 21) = s.mem.read64 (lengthField s))
    (inputs : Inputs s destination padding bytes)
    (added : v.mem.read64 (usedWord s).base = BitVec.ofNat 64 (Discv5.Action.ARM64.used s + length (packetLength s)))
    (header : ∀ i < length (packetLength s), v.mem.read8 ((actionBytes s).base + BitVec.ofNat 64 i) =
      (⟨Action.bufferHeader + Discv5.Action.ARM64.used s, length (packetLength s),
        Discv5.Action.ARM64.used s + length (packetLength s), kind⟩ : Action.Reservation).byte i)
    (first : Boundary s (endpointEntry s v).mem)
    (second : Boundary s (copyEntryState s w).mem)
    (idDone : Copied s (endpointEntry s v) w idEvents (endpoint s) 16 22)
    (recDone : Copied s (copyEntryState s w) t copyEvents (input s) 56 27) :
    Published s ⟨⟨Action.bufferHeader + Discv5.Action.ARM64.used s, length (packetLength s),
      Discv5.Action.ARM64.used s + length (packetLength s), kind⟩, destination, padding, bytes⟩ t := by
  have size := inputs.packetLength
  have cache := inputs.packetBytes
  let a := (actionBytes s).base
  have space := (packet_length_bounds (packetLength s)).1
  have upper := (packet_length_bounds (packetLength s)).2.1
  have n : packetLength s ≤ 1280 := entry.lengthLimit
  have small : 56 + packetLength s ≤ 2^64 := by omega
  have stored : (copyEntryState s w).mem = w.mem.write64 (a + 48#64) (s.mem.read64 (lengthField s)) := by
    change w.mem.write64 (w.readReg64 (.gpr 22) + 48#64) (w.readReg64 (.gpr 21)) = _
    rw [out, count]
  have unchanged (p : Address) (beforeId : ¬Within (a + 16#64) 32 p)
      (beforeData : ¬Within (a + 56#64) (packetLength s) p) (beforeLen : ¬Within (a + 48#64) 8 p) :
      t.mem.cells p = v.mem.cells p := by
    rw [recDone.outside p beforeData]
    rw [stored, write64_outside _ _ _ _ beforeLen]
    exact idDone.outside p beforeId
  have outsideBefore {p : Address} (lower : p.toNat < a.toNat) (offset width : Nat)
      (fitsCopy : offset + width ≤ length (packetLength s)) :
      ¬Within (a + BitVec.ofNat 64 offset) width p := by
    intro hit
    have proof := inside_action entry fits fitsCopy hit
    change a.toNat ≤ p.toNat ∧ _ at proof
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← added]
    apply read_word
    intro i hi
    have eq : (usedWord s).base + BitVec.ofNat 64 i =
        Discv5.Action.ARM64.buffer s + BitVec.ofNat 64 (16 + i) := by
      change Discv5.Action.ARM64.buffer s + 16#64 + BitVec.ofNat 64 i = _
      rw [BitVec.add_assoc, BitVec.ofNat_add]
    have lt : ((usedWord s).base + BitVec.ofNat 64 i).toNat < a.toNat := by
      rw [eq, show a.toNat = _ from action_base_nat entry fits]
      have extent := available_extent entry fits
      have valid := entry.bufferValid
      change (Discv5.Action.ARM64.buffer s).toNat + actual ≤ 2^64 at valid
      have noWrap : (Discv5.Action.ARM64.buffer s).toNat + (16 + i) < 2^64 := by
        unfold Action.bufferHeader at extent
        omega
      have iSmall : 16 + i < 2^64 := by omega
      rw [BitVec.toNat_add_of_lt (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt iSmall]; exact noWrap),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt iSmall]
      unfold Action.bufferHeader
      omega
    exact unchanged _ (outsideBefore lt 16 32 (by omega)) (outsideBefore lt 56 _ space)
      (outsideBefore lt 48 8 (by omega))
  · intro i hi
    change i < 16 at hi
    change t.mem.read8 (a + BitVec.ofNat 64 i) = _
    unfold Memory.read8
    rw [unchanged _ (span_excludes a (by omega) (by decide : 16+32 ≤ 2^64) (.inl hi))
      (span_excludes a (by omega) small (.inl (by omega))) (span_excludes a (by omega) (by decide : 48+8 ≤ 2^64) (.inl (by omega)))]
    exact header i (by omega)
  · intro i
    have hi := i.isLt
    rw [show BitVec.ofNat 64 (endpointOffset+i.val) = 16#64 + BitVec.ofNat 64 i.val from BitVec.ofNat_add 16 i.val, ← BitVec.add_assoc]
    have excluded := span_excludes a (i := 16+i.val) (by omega) small (.inl (by omega))
    have notLength := span_excludes a (i := 16+i.val) (by omega)
      (by decide : 48+8 ≤ 2^64) (.inl (by omega))
    have same : t.mem.cells (a + 16#64 + BitVec.ofNat 64 i.val) = w.mem.cells (a + 16#64 + BitVec.ofNat 64 i.val) := by
      rw [BitVec.add_assoc, show 16#64 = BitVec.ofNat 64 16 by rfl, ← BitVec.ofNat_add]
      rw [recDone.outside _ excluded, stored, write64_outside _ _ _ _ notLength]
    have read := byte_copied hi idDone.bytes
    change t.mem.read8 (a + 16#64 + BitVec.ofNat 64 i.val) = _
    unfold Memory.read8
    rw [same]
    change w.mem.read8 (a + 16#64 + BitVec.ofNat 64 i.val) = _
    rw [read]
    have cell := first.inputCells entry (r := endpoint s) (by simp [readRegions]) (offset_in entry.endpointValid hi)
    unfold Memory.read8 at *
    rw [cell]
    exact inputs.endpointBytes i
  · have lenWord : s.mem.read64 (lengthField s) = BitVec.ofNat 64 bytes.size := by
      rw [size]
      unfold packetLength
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    change t.mem.read64 (a + 48#64) = _
    rw [← lenWord, ← read64_write64 w.mem (a + 48#64) (s.mem.read64 (lengthField s)), ← stored]
    apply read_word
    intro i hi
    change t.mem.cells (a + BitVec.ofNat 64 48 + BitVec.ofNat 64 i) = (copyEntryState s w).mem.cells _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact recDone.outside _ (span_excludes a (by omega : 48+i < 2^64) small (.inl (by omega)))
  · intro i hi
    have fitsI : i < packetLength s := size ▸ hi
    have read := byte_copied fitsI recDone.bytes
    rw [show BitVec.ofNat 64 (dataOffset+i) = 56#64 + BitVec.ofNat 64 i from BitVec.ofNat_add 56 i, ← BitVec.add_assoc, read]
    rw [← cache i hi]
    unfold Memory.read8
    rw [second.inputCells entry (by simp [readRegions]) (offset_in (input_valid entry) fitsI)]
  · intro i lower fit
    rw [size] at lower fit
    change 56 + packetLength s ≤ i at lower
    have boundI : i < 2^64 := by omega
    unfold Memory.read8
    rw [unchanged _ (span_excludes a boundI (by decide : 16+32 ≤ 2^64) (.inr (by omega)))
      (span_excludes a boundI small (.inr lower)) (span_excludes a boundI (by decide : 48+8 ≤ 2^64) (.inr (by omega)))]
    have val := header i fit
    unfold Action.Reservation.byte at val
    rw [if_neg (by omega : ¬i < 8), if_neg (by unfold Action.actionHeader; omega)] at val
    exact val

end Discv5.SendPacket.ARM64
