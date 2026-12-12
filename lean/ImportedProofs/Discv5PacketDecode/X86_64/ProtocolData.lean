import ImportedProofs.Discv5PacketDecode.X86_64.ProtocolPath
import Proofs.Discv5BucketX86_64Memory

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Discv5.Bucket.X86_64 (readN_bit)
open Crypto.X86_64 (byteView_read)
open EthLibPacket.Networking.Discv5 (NodeId PROTOCOL_ID)
open EthLibPacket.Cryptography.Aes (Block)

set_option maxRecDepth 12000

theorem word_bytes_iff (m : Mem) (left right : Val) (sz : Size) :
    Value.trunc sz (m.readSize sz left) = Value.trunc sz (m.readSize sz right) ↔
    ∀ j < sz.bytes, m.read (left + BitVec.ofNat 64 j) = m.read (right + BitVec.ofNat 64 j) := by
  have width : sz.bits = 8 * sz.bytes := by cases sz <;> decide
  have full : sz.bits ≤ 64 := by cases sz <;> decide
  constructor
  · intro equal j fit
    apply BitVec.eq_of_getLsbD_eq
    intro i bit
    have bound : 8 * j + i < sz.bits := by omega
    have same := congrArg (fun x : Val => x.getLsbD (8 * j + i)) equal
    dsimp only at same
    rw [Value.trunc_getLsbD_low _ _ _ bound, Value.trunc_getLsbD_low _ _ _ bound] at same
    exact (readN_bit m left sz.bytes j i fit bit (by omega)).symm.trans
      (same.trans (readN_bit m right sz.bytes j i fit bit (by omega)))
  · intro bytes
    apply BitVec.eq_of_getLsbD_eq
    intro i word
    by_cases low : i < sz.bits
    · rw [Value.trunc_getLsbD_low _ _ _ low, Value.trunc_getLsbD_low _ _ _ low]
      have address : 8 * (i / 8) + i % 8 = i := by omega
      have fit : i / 8 < sz.bytes := by omega
      have bit : i % 8 < 8 := by omega
      change (m.readN left sz.bytes).getLsbD i = (m.readN right sz.bytes).getLsbD i
      rw [← address, readN_bit _ _ _ _ _ fit bit (by omega), readN_bit _ _ _ _ _ fit bit (by omega), bytes _ fit]
    · rw [Value.trunc_getLsbD_high _ _ _ (by omega), Value.trunc_getLsbD_high _ _ _ (by omega)]


theorem protocol_bytes_test (s : Cpu) :
    protocolRejected s = false ↔ ∀ j < 6,
      s.mem.read (s.regs.get .r15 + BitVec.ofNat 64 j) =
        s.mem.read (s.regs.get .rax + BitVec.ofNat 64 j) := by
  rw [protocol_word_tests]
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_not, word_bytes_iff]
  change (∀ j < 4, _) ∧ (∀ j < 2, _) ↔ _
  constructor
  · rintro ⟨lo, hi⟩ j fit
    by_cases first : j < 4
    · exact lo j first
    · have offset : 4 + (j - 4) = j := by omega
      have same := hi (j - 4) (by omega)
      simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, offset] using same
  · intro all
    refine ⟨fun j fit => all j (by omega), ?_⟩
    intro j fit
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact all (4 + j) (by omega)

def clearBytes (packet : ByteList) (node : NodeId) (iv : Block) : List UInt8 :=
  (maskOutput packet.bytes node iv).bytes.data.toList

theorem clear_bytes_length (packet : ByteList) (node : NodeId) (iv : Block) :
    (clearBytes packet node iv).length = min 496 (packet.bytes.size - 16) := by
  simp only [clearBytes, Array.length_toList]
  change (unmasked node iv (maskInput packet.bytes).bytes).size = _
  rw [unmasked_length, mask_input_count]

theorem Unmasked.clear_bytes {p : Program} {initial out : Cpu} {packet : ByteList}
    {node : NodeId} {iv : Block} (ready : Unmasked p initial out packet node iv) :
    Bytes out.mem (plaintextBase initial) (clearBytes packet node iv) := by
  intro j fit
  have room : j < (maskOutput packet.bytes node iv).bytes.size := by
    exact fit
  have actual := ready.plaintext.bytes ⟨j, room⟩
  rw [byteView_read] at actual
  change out.mem.read (privateStack initial + 520#64 + BitVec.ofNat 64 (24 + j)) = _ at actual
  have addr : privateStack initial + 520#64 + BitVec.ofNat 64 (24 + j) =
      plaintextBase initial + BitVec.ofNat 64 j := by
    unfold plaintextBase
    rw [BitVec.ofNat_add, ← BitVec.add_assoc (privateStack initial + 520#64),
      BitVec.add_assoc (privateStack initial) 520#64, show 520#64 + BitVec.ofNat 64 24 = 544#64 by decide]
  rw [addr] at actual
  rw [getElem!_pos (maskOutput packet.bytes node iv).bytes j room] at actual
  change _ = ((maskOutput packet.bytes node iv).bytes.data.toList)[j].toBitVec
  rw [Array.getElem_toList]
  exact actual

theorem Entry.protocol_policy {p : Program} {a : Authority} {initial unmasked s : Cpu}
    {packet : ByteList} {node : NodeId} {iv : Block} (entry : Entry p a initial packet node)
    (ready : Unmasked p initial unmasked packet node iv)
    (size : WellSized packet) (memory : s.mem = unmasked.mem)
    (plain : s.regs.get .r15 = plaintextBase initial) (name : s.regs.get .rax = p.protocol.base) :
    protocolRejected s = false ↔ (clearBytes packet node iv).take 6 = PROTOCOL_ID := by
  have fit : 6 ≤ (clearBytes packet node iv).length := by
    rw [clear_bytes_length, Nat.le_min]
    exact ⟨by decide, by have := size.1; omega⟩
  have nameSize : PROTOCOL_ID.length = 6 := by decide +kernel
  have protocol : Discv5.PacketDecode.X86_64.protocolBytes = PROTOCOL_ID := by decide +kernel
  rw [protocol_bytes_test, plain, name, memory]
  have constant : Bytes unmasked.mem p.protocol.base PROTOCOL_ID := by
    intro i valid
    have position : (p.scope initial packet.size).shared (p.protocol.base + BitVec.ofNat 64 i) :=
      .inr (.inr (.inr (.inl (Crypto.ARM64.Imported.caller_region_contains_offset _
        entry.protocolPlaced i (by rw [nameSize] at valid; exact valid)))))
    have loaded := entry.protocolBytes
    rw [protocol] at loaded
    exact (ready.shared _ position).trans (loaded i valid)
  have takeSize : ((clearBytes packet node iv).take 6).length = 6 := by
    rw [List.length_take, Nat.min_eq_left fit]
  have readPlain (i : Nat) (valid : i < 6) :
      unmasked.mem.read (plaintextBase initial + BitVec.ofNat 64 i) =
        (((clearBytes packet node iv).take 6)[i]'(by omega)).toBitVec := by
    rw [List.getElem_take]
    exact ready.clear_bytes i (by omega)
  constructor
  · intro same
    apply List.ext_getElem (takeSize.trans nameSize.symm)
    intro i ih jh
    have valid : i < 6 := takeSize ▸ ih
    exact UInt8.toBitVec_inj.mp <|
      (readPlain i valid).symm.trans ((same i valid).trans (constant i jh))
  · intro same i valid
    rw [readPlain i valid, constant i (by omega)]
    exact congrArg UInt8.toBitVec (List.getElem_of_eq same (i := i) (by omega))

end Discv5.PacketDecode.X86_64
