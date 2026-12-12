import ImportedProofs.Discv5PacketDecode.X86_64.Descriptors
import Reference.Discv5PacketDecodeAuth

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset read8_write8 read8_write64_outside_ne)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.X86_64 (byteView byteView_read byteView_read64 byteView_write64)
open EthLibPacket.Networking.Discv5 (Authdata NodeId)
open EthLibPacket.Cryptography.Aes (Block)

attribute [local irreducible] Mem.readSize Mem.writeSize

theorem copy_word_byte (dst src : Mem) (a b : Val) (i : Nat) (fit : i < 8) :
    (dst.writeSize .q a (src.readSize .q b)).read (a + BitVec.ofNat 64 i) =
      src.read (b + BitVec.ofNat 64 i) := by
  rw [← byteView_read, byteView_write64, byteView_read64]
  interval_cases i <;>
    simp (config := { decide := true }) [Arm64.Memory.write64, Arm64.Memory.read64,
      read8_write8] <;>
    apply BitVec.eq_of_getLsbD_eq <;> intro k bound <;>
    (repeat' first | rw [BitVec.getLsbD_extractLsb'] | rw [BitVec.getLsbD_append]) <;>
    interval_cases k <;> simp (config := { decide := true })

theorem Entry.written_iv {p : Program} {a : Authority} {initial current : Cpu} {packet : ByteList}
    {node : NodeId} (entry : Entry p a initial packet node) (ready : IvStart initial current packet)
    (enough : 16 ≤ packet.bytes.size) :
    ∃ iv : Block, Authdata.vectorOf 16 (packet.bytes.data.toList.take 16) = some iv ∧
      ∀ i : Fin 16, (writtenIV current).read (initial.regs.rdx + BitVec.ofNat 64 i.val) = iv[i].toBitVec := by
  let h := initial.regs.rdx
  let b := packetData initial packet
  let fst := current.mem.writeSize .q h (current.mem.readSize .q b)
  have word2 : fst.readSize .q (b + 8#64) = current.mem.readSize .q (b + 8#64) := by
    apply read_word_congr
    intro j fit
    have held : (packetRegion initial packet.size).Contains (b + 8#64 + BitVec.ofNat 64 j) := by
      dsimp only [b, packetData]
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      have space := entry.packetLayout.2.2.2
      exact caller_region_contains_offset _ entry.packetPlaced _ (by change _ < packet.size; omega)
    have outside : ¬(headerRegion initial).Contains (b + 8#64 + BitVec.ofNat 64 j) :=
      fun inside => entry.apart _ (.inl held) (.inl inside)
    have untouched := write_word_outside (m := current.mem) entry.headerPlaced 0 (by decide : 0 + 8 ≤ 1064)
      (current.mem.readSize .q b) (b + 8#64 + BitVec.ofNat 64 j) outside
    simpa [fst, h, headerRegion] using untouched
  have exactMemory : writtenIV current = fst.writeSize .q (h + 8#64) (current.mem.readSize .q (b + 8#64)) := by
    unfold writtenIV
    rw [ready.payload, ready.header]
    change fst.writeSize .q (h + 8#64) (fst.readSize .q (b + 8#64)) = _
    rw [word2]
  have len : (packet.bytes.data.toList.take 16).length = 16 := by
    rw [List.length_take, Array.length_toList]
    exact Nat.min_eq_left enough
  obtain ⟨iv, parsed, values⟩ := vectorOf_exists len
  refine ⟨iv, parsed, ?_⟩
  intro i
  have read : (writtenIV current).read (h + BitVec.ofNat 64 i.val) =
      current.mem.read (b + BitVec.ofNat 64 i.val) := by
    rw [exactMemory]
    by_cases first : i.val < 8
    · have outside (j : Fin 8) :
          h + BitVec.ofNat 64 i.val ≠ h + 8#64 + BitVec.ofNat 64 j.val := by
        intro collision
        rw [BitVec.add_assoc, ← BitVec.ofNat_add] at collision
        have pos := congrArg (fun x : Val => (x - h).toNat) collision
        simp only [Crypto.ARM64.Imported.address_delta, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : i.val < 2 ^ 64),
          Nat.mod_eq_of_lt (by have := j.isLt; omega : 8 + j.val < 2 ^ 64)] at pos
        omega
      have keep : (fst.writeSize .q (h + 8#64) (current.mem.readSize .q (b + 8#64))).read
          (h + BitVec.ofNat 64 i.val) = fst.read (h + BitVec.ofNat 64 i.val) := by
        rw [← byteView_read, byteView_write64]
        exact read8_write64_outside_ne _ _ _ _ outside
      rw [keep]
      exact copy_word_byte _ _ _ _ _ first
    · have lane : i.val - 8 < 8 := by have := i.isLt; omega
      have split : BitVec.ofNat 64 i.val = 8#64 + BitVec.ofNat 64 (i.val - 8) := by
        rw [← BitVec.ofNat_add]
        congr 1
        omega
      rw [split, ← BitVec.add_assoc, ← BitVec.add_assoc]
      exact copy_word_byte _ _ _ _ _ lane
  have inside : i.val < packet.bytes.size := Nat.lt_of_lt_of_le i.isLt enough
  have original := ready.encoded.bytes ⟨i.val, inside⟩
  rw [getElem!_pos packet.bytes i.val inside] at original
  have item := List.getElem_of_eq values (i := i.val) (by simp)
  rw [List.getElem_take, Array.getElem_toList] at item
  change (writtenIV current).read (h + BitVec.ofNat 64 i.val) = _
  rw [read]
  change current.mem.read ((initial.regs.rdi + BitVec.ofNat 64 packet.offset) + BitVec.ofNat 64 i.val) = _
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact original.trans (congrArg UInt8.toBitVec item.symm)

theorem Entry.mask_prefix_iv {p : Program} {a : Authority} {initial current before : Cpu} {packet : ByteList}
    {node : NodeId} (entry : Entry p a initial packet node)
    (ready : IvStart initial current packet) (sized : WellSized packet)
    (memory : before.mem = maskDescriptors (runLinear maskCount (runLinear setIV current))) :
    ∃ iv : Block, Authdata.vectorOf 16 (packet.bytes.data.toList.take 16) = some iv ∧
      ∀ i : Fin 16, before.mem.read (initial.regs.rdx + BitVec.ofNat 64 i.val) = iv[i].toBitVec := by
  have size := sized.1
  obtain ⟨iv, found, bytes⟩ := entry.written_iv ready (by omega)
  let ivDone := runLinear setIV current
  let counted := runLinear maskCount ivDone
  obtain ⟨_, live, _, _, ivMem, _, _, ivLen, ivSp⟩ := iv_state current ready.live
  have enough : 16 ≤ (ivDone.regs.get .r14).toNat := by
    rw [ivLen]
    change 16 ≤ current.regs.r14.toNat
    rw [ready.length]
    omega
  obtain ⟨_, _, countMem, regs⟩ := mask_count_state ivDone live enough
  have stack : counted.regs.get .rsp = privateStack initial := by rw [regs]; exact ivSp.trans ready.sp
  refine ⟨iv, found, ?_⟩
  intro i
  let address := initial.regs.rdx + BitVec.ofNat 64 i.val
  have boundary : (headerRegion initial).Contains address :=
    caller_region_contains_offset _ entry.headerPlaced i.val (by have := i.isLt; change i.val < 1064; omega)
  have outside : ¬(stackRegion initial).Contains address := fun h => entry.stackHeader _ ⟨h, boundary⟩
  have keep (m : Mem) (off : Nat) (fit : off + 8 ≤ 1112) (value : Val) :
      (m.writeSize .q (privateStack initial + BitVec.ofNat 64 off) value).read address = m.read address := by
    rw [privateStack_base]
    exact write_word_outside entry.stack_valid _ (by change 1432 + off + 8 ≤ 2544; omega) _ _ outside
  have keepZero (m : Mem) (value : Val) :
      (m.writeSize .q (privateStack initial) value).read address = m.read address := by
    simpa only [BitVec.add_zero] using keep m 0 (by decide) value
  change before.mem.read address = _
  rw [memory]
  change (maskDescriptors counted).read address = _
  dsimp only [maskDescriptors]
  rw [stack, keep _ 528 (by decide), keep _ 520 (by decide), keep _ 536 (by decide),
    keep _ 8 (by decide), keepZero, keep _ 16 (by decide), countMem, ivMem]
  exact bytes i

theorem Entry.iv_after_copy {p : Program} {a : Authority} {initial before : Cpu} {after : Mem}
    {packet : ByteList} {node : NodeId} (entry : Entry p a initial packet node)
    (prepared : MaskPrepared initial before packet) {iv : Block}
    (hold : ∀ i : Fin 16, before.mem.read (initial.regs.rdx + BitVec.ofNat 64 i.val) = iv[i].toBitVec)
    (copied : ∀ x, ¬(maskTarget initial packet).Contains x →
      after.read x = (CallState before p.copy).mem.read x) :
    ∀ i : Fin 16, after.read (initial.regs.rdx + BitVec.ofNat 64 i.val) = iv[i].toBitVec := by
  intro i
  let address := initial.regs.rdx + BitVec.ofNat 64 i.val
  have header : (headerRegion initial).Contains address :=
    caller_region_contains_offset _ entry.headerPlaced i.val (by have := i.isLt; change i.val < 1064; omega)
  have noStack : ¬(stackRegion initial).Contains address := fun h => entry.stackHeader _ ⟨h, header⟩
  have noSlots : ¬(childSlot initial).Contains address := fun h =>
    noStack (Crypto.HMACSHA256.regionSlice_inside _ _ _ entry.stack_valid (by decide : 1424 + 8 ≤ 2544) address h)
  have noMask : ¬(maskTarget initial packet).Contains address := fun h =>
    noStack (Crypto.HMACSHA256.regionSlice_inside _ _ _ entry.stack_valid (mask_target_fits packet) address h)
  change after.read address = _
  rw [copied address noMask, call_write_frame prepared.sp entry.child_slot_valid noSlots]
  exact hold i

end Discv5.PacketDecode.X86_64
