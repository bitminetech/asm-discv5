import ImportedProofs.Discv5PacketDecode.X86_64.AssociatedDataStage

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read byteView_read64)
open Crypto.HMACSHA256 (EncodedByteList regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset)

theorem Bytes.append {m : Mem} {base : Val} {left right : List UInt8}
    (a : Bytes m base left) (b : Bytes m (base + BitVec.ofNat 64 left.length) right) :
    Bytes m base (left ++ right) := by
  intro i hi
  by_cases h : i < left.length
  · rw [List.getElem_append_left h]
    exact a i h
  · rw [List.getElem_append_right (Nat.le_of_not_lt h)]
    have index : i - left.length < right.length := by simp only [List.length_append] at hi; omega
    have byteAt := b (i - left.length) index
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le (Nat.le_of_not_lt h)] at byteAt

theorem encoded_list_bytes {m : Mem} {base : Val} {capacity : Nat} {bytes : List UInt8}
    (cap : wordAt m base 0 = BitVec.ofNat 64 capacity) (offset : wordAt m base 8 = 24#64)
    (count : wordAt m base 16 = BitVec.ofNat 64 bytes.length)
    (payload : Bytes m (base + 24#64) bytes) :
    EncodedByteList (byteView m) base ⟨capacity, 24, ⟨bytes.toArray⟩⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [byteView_read64, wordAt, BitVec.add_zero] using cap
  · simpa only [byteView_read64, wordAt] using offset
  · simpa only [byteView_read64, wordAt, List.size_toArray] using count
  · intro i
    have hi : i.val < bytes.length := by simpa only [List.size_toArray] using i.isLt
    let data : ByteArray := ⟨bytes.toArray⟩
    change (byteView m).read8 (base + BitVec.ofNat 64 (24 + i.val)) = data[i.val]!.toBitVec
    rw [getElem!_pos data i.val i.isLt, BitVec.ofNat_add, ← BitVec.add_assoc, byteView_read]
    change m.read (base + 24#64 + BitVec.ofNat 64 i.val) = bytes.toArray[i.val].toBitVec
    rw [List.getElem_toArray]
    exact payload i.val hi

theorem Entry.header_copy_agrees {p : Program} {a : Authority} {initial before out : Cpu}
    {packet : ByteList} {node : EthLibPacket.Networking.Discv5.NodeId}
    (entry : Entry p a initial packet node) {c : Callee} {dst : Nat} {bytes : List UInt8}
    (copy : HeaderCopyResult p initial before out c dst bytes) (written : dst + bytes.length ≤ 1064)
    {off len : Nat} (inside : off + len ≤ 1064) (apart : off + len ≤ dst ∨ dst + bytes.length ≤ off) :
    ∀ x, (headerSlice initial off len).Contains x → out.mem.read x = before.mem.read x := by
  intro x held
  apply copy.frame x
  · intro hit
    rcases apart with earlier | later
    · exact regionSlices_disjoint _ off len dst bytes.length entry.headerPlaced earlier written x ⟨held, hit⟩
    · exact regionSlices_disjoint _ dst bytes.length off len entry.headerPlaced later inside x ⟨hit, held⟩
  · exact fun hit => entry.stackHeader x
      ⟨regionSlice_inside _ 1424 8 entry.stack_valid (by change 1432 ≤ 2544; decide) x hit, regionSlice_inside _ _ _ entry.headerPlaced inside x held⟩

attribute [local irreducible] Mem.readSize

set_option maxRecDepth 12000 in
theorem Entry.associated_encoded {p : Program} {a : Authority} {initial s before out : Cpu}
    {packet : ByteList} {node : EthLibPacket.Networking.Discv5.NodeId}
    {iv : EthLibPacket.Cryptography.Aes.Block} (entry : Entry p a initial packet node)
    (ready : AssociatedIvReady p initial s packet node iv)
    (passed : ¬badEnvelope (clearFlag packet node iv) packet.bytes.size
      (authSize (clearBytes packet node iv)))
    (same : before.mem = s.mem)
    (copy : HeaderCopyResult p initial before out .copyAssociated 568
      ((clearBytes packet node iv).take (23 + authSize (clearBytes packet node iv)))) :
    EncodedByteList (byteView out.mem) (initial.regs.rdx + 528#64)
      ⟨536, 24, ⟨(iv.toList ++ (clearBytes packet node iv).take
        (23 + authSize (clearBytes packet node iv))).toArray⟩⟩ := by
  let bytes := (clearBytes packet node iv).take (23 + authSize (clearBytes packet node iv))
  have ⟨bound, length⟩ := associated_data_sizes packet node iv passed
  have fits : 568 + bytes.length ≤ 1064 := by change 568 + _ ≤ 1064; rw [length]; omega
  have agree : ∀ x, (headerSlice initial 528 40).Contains x → out.mem.read x = s.mem.read x := by
    intro x inside
    rw [← same]
    exact entry.header_copy_agrees copy fits (by decide) (.inl (by decide)) x inside
  let r := headerSlice initial 528 40
  have base : r.base = initial.regs.rdx + 528#64 := rfl
  have valid : r.Valid := regionSlice_valid _ _ _ entry.headerPlaced (by change 568 ≤ 1064; decide)
  have readWord (off : Nat) (room : off + 8 ≤ 40) :
      wordAt out.mem (initial.regs.rdx + 528#64) off =
      wordAt s.mem initial.regs.rdx (528 + off) := by
    unfold wordAt
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    have result := region_word_agrees (r := r) valid agree off room
    rwa [base] at result
  have count : (iv.toList ++ bytes).length = 39 + authSize (clearBytes packet node iv) := by
    change List.length (iv.toList ++ _) = _
    rw [List.length_append, Vector.length_toList, length]
    omega
  have stillIv : Bytes out.mem (initial.regs.rdx + 528#64 + 24#64) iv.toList := by
    have address : r.base + 24#64 = initial.regs.rdx + 552#64 := by rw [base, BitVec.add_assoc]; rfl
    have start : Bytes s.mem (r.base + BitVec.ofNat 64 24) iv.toList := address ▸ ready.ivData
    have result := bytes_agree (r := r) valid agree 24 (by change 24 + iv.toList.length ≤ 40; rw [Vector.length_toList]) start
    rwa [base] at result
  have tail : Bytes out.mem (initial.regs.rdx + 528#64 + 24#64 + BitVec.ofNat 64 iv.toList.length) bytes := by
    rw [Vector.length_toList, BitVec.add_assoc, BitVec.add_assoc]
    exact copy.data
  apply encoded_list_bytes
  · exact (readWord 0 (by decide)).trans ready.words.capacity
  · exact (readWord 8 (by decide)).trans ready.words.offset
  · rw [count]
    exact (readWord 16 (by decide)).trans ready.words.length
  · exact stillIv.append tail

end Discv5.PacketDecode.X86_64
