import ImportedProofs.Discv5ChallengeNew.RISCV64.ParentStages
import Proofs.Discv5StoreBEEthLib

namespace Discv5.ChallengeNew.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (read64_of_bytes)

def BytesAt (m : Memory) (base : Addr) (bytes : List Byte) : Prop :=
  ∀ i < bytes.length, m.read8 (base + BitVec.ofNat 64 i) = bytes[i]!

theorem BytesAt.combine {m : Memory} {base : Addr} {left right : List Byte}
    (before : BytesAt m base left) (after : BytesAt m (base + BitVec.ofNat 64 left.length) right) :
    BytesAt m base (left ++ right) := by
  intro i within
  by_cases first : i < left.length
  · rw [getElem!_pos (left ++ right) i within, List.getElem_append_left first, ← getElem!_pos left i first]
    exact before i first
  · have last : i - left.length < right.length := by rw [List.length_append] at within; omega
    have joined : i = left.length + (i - left.length) := by omega
    have atRight := after (i - left.length) last
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← joined] at atRight
    rw [getElem!_pos (left ++ right) i within, List.getElem_append_right (by omega), ← getElem!_pos right (i - left.length) last]
    exact atRight

theorem BytesAt.retain {before later : Memory} {base : Addr} {bytes : List Byte}
    (known : BytesAt before base bytes)
    (kept : ∀ i < bytes.length, later.read8 (base + BitVec.ofNat 64 i) = before.read8 (base + BitVec.ofNat 64 i)) :
    BytesAt later base bytes := fun i within => (kept i within).trans (known i within)

def drawBytes (key : Random.Reference.Key) (cnt : Word) : List Byte :=
  (draw16 key cnt).toList.map UInt8.toBitVec

theorem drawBytes_get (key : Random.Reference.Key) (cnt : Word) {i : Nat} (within : i < 16) :
    (drawBytes key cnt)[i]! = (Random.Reference.outputByte key cnt i).toBitVec := by
  rw [getElem!_pos _ _ (by simpa [drawBytes] using within)]
  simp [drawBytes, draw16]

def nonceBytes (i : Input) : List Byte := i.nonce.toList.map UInt8.toBitVec

theorem nonceBytes_get (s : CPU) {i : Nat} (within : i < 12) :
    (nonceBytes (cpuInput s))[i]! = s.mem.read8 (s.reg 10 + 152#64 + BitVec.ofNat 64 i) := by
  rw [getElem!_pos _ _ (by simpa [nonceBytes] using within)]
  simp [nonceBytes, cpuInput]

theorem random_one_counter (s : CPU) (width : s.reg 12 = 16#64) :
    Random.Reference.finalCounter (Random.RISCV64.initialCounter s) (s.reg 12).toNat =
      Random.RISCV64.initialCounter s + 1#64 := by
  rw [width]
  rfl

theorem packet_from_sections {s t : CPU} (i : Input)
    (iv : BytesAt t.mem (s.reg 11 + 72#64) (drawBytes i.randomKey i.randomCounter))
    (protocol : BytesAt t.mem (s.reg 11 + 88#64) Image.protocol)
    (fixed : BytesAt t.mem (s.reg 11 + 94#64) [0#8, 1#8, 1#8])
    (nonce : BytesAt t.mem (s.reg 11 + 97#64) (nonceBytes i))
    (size : BytesAt t.mem (s.reg 11 + 109#64) [0#8, 24#8])
    (idNonce : BytesAt t.mem (s.reg 11 + 111#64) (drawBytes i.randomKey (i.randomCounter + 1#64)))
    (sequence : BytesAt t.mem (s.reg 11 + 127#64) (StoreBE.ethlibEncode (knownSequence i) 8)) :
    BytesAt t.mem (s.reg 11 + 72#64) (reference i).clear := by
  have protocolBytes : Image.protocol = [0x64#8, 0x69#8, 0x73#8, 0x63#8, 0x76#8, 0x35#8] := rfl
  have fixed' : BytesAt t.mem (s.reg 11 + 88#64 + BitVec.ofNat 64 Image.protocol.length) [0#8, 1#8, 1#8] := by
    rw [BitVec.add_assoc]
    exact fixed
  have header := protocol.combine fixed'
  have ivLen : (drawBytes i.randomKey i.randomCounter).length = 16 := by simp [drawBytes]
  have idLen : (drawBytes i.randomKey (i.randomCounter + 1#64)).length = 16 := by simp [drawBytes]
  have nonceLen : (nonceBytes i).length = 12 := by simp [nonceBytes]
  have headerAt : BytesAt t.mem (s.reg 11 + 72#64 + BitVec.ofNat 64 (drawBytes i.randomKey i.randomCounter).length)
      (Image.protocol ++ [0#8, 1#8, 1#8]) := by
    rw [ivLen, BitVec.add_assoc]
    exact header
  have first := iv.combine headerAt
  have nonceAt : BytesAt t.mem (s.reg 11 + 72#64 +
      BitVec.ofNat 64 (drawBytes i.randomKey i.randomCounter ++ (Image.protocol ++ [0#8, 1#8, 1#8])).length)
      (nonceBytes i) := by
    rw [List.length_append, ivLen]
    rw [BitVec.add_assoc]
    exact nonce
  have throughNonce := first.combine nonceAt
  have sizeAt : BytesAt t.mem (s.reg 11 + 72#64 +
      BitVec.ofNat 64 ((drawBytes i.randomKey i.randomCounter ++ (Image.protocol ++ [0#8, 1#8, 1#8])) ++
        nonceBytes i).length) [0#8, 24#8] := by
    rw [List.length_append, List.length_append, ivLen, nonceLen]
    rw [BitVec.add_assoc]
    exact size
  have throughSize := throughNonce.combine sizeAt
  have idAt : BytesAt t.mem (s.reg 11 + 72#64 +
      BitVec.ofNat 64 (((drawBytes i.randomKey i.randomCounter ++ (Image.protocol ++ [0#8, 1#8, 1#8])) ++
        nonceBytes i) ++ [0#8, 24#8]).length) (drawBytes i.randomKey (i.randomCounter + 1#64)) := by
    rw [List.length_append, List.length_append, List.length_append, ivLen, nonceLen]
    rw [BitVec.add_assoc]
    exact idNonce
  have throughId := throughSize.combine idAt
  have seqAt : BytesAt t.mem (s.reg 11 + 72#64 +
      BitVec.ofNat 64 ((((drawBytes i.randomKey i.randomCounter ++ (Image.protocol ++ [0#8, 1#8, 1#8])) ++
        nonceBytes i) ++ [0#8, 24#8]) ++ (drawBytes i.randomKey (i.randomCounter + 1#64))).length)
      (StoreBE.ethlibEncode (knownSequence i) 8) := by
    rw [List.length_append, List.length_append, List.length_append, List.length_append, ivLen, nonceLen, idLen]
    rw [BitVec.add_assoc]
    exact sequence
  simpa only [reference, clearBytes, drawBytes, nonceBytes, protocolBytes, StoreBE.ethlibEncode_eq_encode,
    List.append_assoc, List.cons_append, List.nil_append] using throughId.combine seqAt

end Discv5.ChallengeNew.RISCV64
