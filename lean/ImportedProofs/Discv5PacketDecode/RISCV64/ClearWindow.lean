import Reference.Discv5PacketDecodeLayout
import ImportedProofs.Discv5PacketDecode.RISCV64.CtrReturn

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

open EthLibPacket.Networking.Discv5 (Authdata MIN_PACKET_SIZE MAX_PACKET_SIZE mask)

theorem iv_reference (bytes : ByteArray) (large : 16 ≤ bytes.size) :
    Authdata.vectorOf 16 (bytes.data.toList.take 16) = some (packetIV bytes large) := by
  have length : (bytes.data.toList.take 16).length = 16 := by
    rw [List.length_take, Array.length_toList]
    exact Nat.min_eq_left large
  obtain ⟨v, decoded, items⟩ := vectorOf_exists length
  rw [decoded]
  congr 1
  apply Vector.ext
  intro i h
  have inside : i < v.toList.length := by simpa using h
  have same := List.getElem_of_eq items (i := i) inside
  simpa only [Vector.getElem_toList, List.getElem_take, Array.getElem_toList,
    packetIV, Vector.getElem_ofFn, ByteArray.getElem_eq_getElem_data] using same

theorem packet_reference (localId : NodeId) (bytes : ByteArray)
    (size : 63 ≤ bytes.size ∧ bytes.size ≤ 1280) (large : 16 ≤ bytes.size) :
    let nonce := packetIV bytes large
    reference localId bytes = decodeClear bytes.size nonce (mask localId nonce (masked bytes)) := by
  unfold reference
  rw [if_neg (show ¬(bytes.size < MIN_PACKET_SIZE ∨ MAX_PACKET_SIZE < bytes.size) by
    change ¬(bytes.size < 63 ∨ 1280 < bytes.size); omega)]
  change (Authdata.vectorOf 16 (bytes.data.toList.take 16)).bind _ = _
  rw [iv_reference bytes large]
  rfl

def clearBase (s : CPU) := frameBase s + 656#64

theorem clear_window
    (encoded : EncodedByteList s.mem (frameBase initial + 632#64) (maskOutputValue packet.bytes node iv)) :
    Bytes s.mem (clearBase initial) (mask node iv (masked packet.bytes)) := by
  rw [unmasked_agrees]
  let plain := (maskOutputValue packet.bytes node iv).bytes
  change Bytes s.mem (clearBase initial) plain.data.toList
  intro i hi
  have fit : i < plain.size := by rw [Array.length_toList] at hi; exact hi
  have byte := encoded.bytes ⟨i, fit⟩
  change s.mem.read8 (frameBase initial + 632#64 + BitVec.ofNat 64 (24 + i)) = plain[i]!.toBitVec at byte
  rw [getElem!_pos plain i fit, BitVec.ofNat_add, ← BitVec.add_assoc] at byte
  have join : frameBase initial + 632#64 + BitVec.ofNat 64 24 = clearBase initial := by
    rw [BitVec.add_assoc]
    rfl
  rw [join] at byte
  rw [Array.getElem_toList]
  exact byte

theorem clear_read (entry : Entry linked initial packet node) (live : Live linked initial packet s)
    {i : Nat} (bound : i < 496) :
    s.mem.canRead (clearBase initial + BitVec.ofNat 64 i) 1 = true := by
  rw [clearBase, BitVec.add_assoc, show (656#64 : Addr) = BitVec.ofNat 64 656 from rfl, ← BitVec.ofNat_add]
  exact live.reads _ _ (entry.stackAccess.bytes _ (frame_byte_stack entry _ (by omega)))

end Discv5.PacketDecode.RISCV64
