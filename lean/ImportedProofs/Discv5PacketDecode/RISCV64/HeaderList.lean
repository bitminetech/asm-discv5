import ImportedProofs.Discv5PacketDecode.RISCV64.HeaderKeep

namespace Discv5.PacketDecode.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Reference (ByteList)
open Crypto.HMACSHA256 (EncodedByteList)
open Discv5.LogDistance.RISCV64 (Site)
open Discv5.Reseed.RISCV64 (sameExec TranslatedMemory VirtualState PeerPlatform PeerWrite PeerLocalPath
  ScheduledCopyPath ObservationGranted NativeEffects applyPeer fetchGranules)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Copy.RISCV64 (Placement publicTrace)
open Discv5.Random.RISCV64 (CopyRegionGrant)
open Discv5.MessageDecrypt.RISCV64 (CopyResult)
open Crypto.ARM64.Imported (caller_region_read)
open EthLibPacket.Networking.Discv5 (NodeId)

set_option maxRecDepth 18000
set_option maxHeartbeats 450000

open Discv5.Reseed.RISCV64 (SamePermission)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)

variable {linked : LinkedImage} {initial s : CPU} {packet : ByteList} {node : NodeId}
  {layout : TranslatedMemory} {ordinary : Addr → Prop} {start m : RegisterMachine}
  {placement : Placement}

open Crypto.AES128CTR.RISCV64 hiding constantRegion literalAddress Op
open Crypto.ChaCha20 (atByte)
open EthLibPacket.Networking.Discv5 (maskingKey)
open EthLibPacket.Cryptography.Aes (Block)
open Discv5.MessageDecrypt.RISCV64 (restoreRights noLogicalOutsideWrite)
open Crypto.Baseline (CallAccess)
open LeanRV64D
variable {iv : Block} {t : CPU}

theorem encoded_list_bytes {m : Memory} {p : Addr} {capacity : Nat} {bytes : List UInt8}
    (cap : m.read64 p = BitVec.ofNat 64 capacity) (offset : m.read64 (p + 8#64) = 24#64)
    (count : m.read64 (p + 16#64) = BitVec.ofNat 64 bytes.length)
    (payload : Bytes m (p + 24#64) bytes) : EncodedByteList m p ⟨capacity, 24, ⟨bytes.toArray⟩⟩ := by
  refine ⟨cap, offset, ?_, ?_⟩
  · simpa only [List.size_toArray] using count
  · intro i
    have hi : i.val < bytes.length := by simpa only [List.size_toArray] using i.isLt
    let data : ByteArray := ⟨bytes.toArray⟩
    change m.read8 (p + BitVec.ofNat 64 (24 + i.val)) = data[i.val]!.toBitVec
    rw [getElem!_pos data i.val i.isLt, BitVec.ofNat_add, ← BitVec.add_assoc]
    change m.read8 (p + 24#64 + BitVec.ofNat 64 i.val) = bytes.toArray[i.val].toBitVec
    rw [List.getElem_toArray]
    exact payload i.val hi

theorem Bytes.append {m : Memory} {base : Addr} {left right : List UInt8}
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


structure HeaderList (mem : Memory) (base : Addr) (capacity : Nat) (data : List UInt8) : Prop where
  desc : Descriptor mem base (BitVec.ofNat 64 capacity) (BitVec.ofNat 64 data.length)
  payload : Bytes mem (base + 24#64) data

theorem HeaderList.encoded {mem : Memory} {base : Addr} {capacity : Nat} {data : List UInt8}
    (value : HeaderList mem base capacity data) :
    EncodedByteList mem base ⟨capacity, 24, ⟨data.toArray⟩⟩ :=
  encoded_list_bytes value.desc.size value.desc.offset value.desc.countValue value.payload

theorem HeaderList.byteArray {mem : Memory} {base : Addr} {capacity : Nat} {data : ByteArray}
    (value : HeaderList mem base capacity data.data.toList) :
    EncodedByteList mem base ⟨capacity, 24, data⟩ := by
  have h := value.encoded
  rw [Array.toArray_toList] at h
  exact h

theorem HeaderWrites.list {lo hi capacity : Nat} {data : List UInt8}
    (writes : HeaderWrites initial s t lo hi) (bound : hi ≤ 1064)
    (j : Nat) (fit : j + 24 + data.length ≤ 1064) (away : j + 24 + data.length ≤ lo ∨ hi ≤ j)
    (value : HeaderList s.mem (initial.reg 12 + BitVec.ofNat 64 j) capacity data) :
    HeaderList t.mem (initial.reg 12 + BitVec.ofNat 64 j) capacity data := by
  refine ⟨writes.descriptor bound j (by omega) (by omega) value.desc, ?_⟩
  have prior := value.payload
  rw [BitVec.add_assoc, show (24#64 : Addr) = BitVec.ofNat 64 24 by rfl, ← BitVec.ofNat_add] at prior ⊢
  exact writes.bytes bound (j + 24) fit (by omega) prior

end Discv5.PacketDecode.RISCV64
