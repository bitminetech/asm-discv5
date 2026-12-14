import ImportedProofs.Discv5PacketDecode.RISCV64.MessageResult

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

open EthLibPacket.Networking.Discv5 (Authdata PROTOCOL_ID mask)
variable {iv' : Block} {flag : UInt8} {nonce : Vector UInt8 12} {data assoc : List UInt8}
  {count : Nat}
def handshakeFits (bytes : List UInt8) : Prop :=
  131 ≤ bytes.length ∧ bytes[32]? = some 64 ∧ bytes[33]? = some 33 ∧ bytes.length ≤ 431

instance (bytes : List UInt8) : Decidable (handshakeFits bytes) :=
  inferInstanceAs (Decidable (131 ≤ bytes.length ∧ bytes[32]? = some 64 ∧ bytes[33]? = some 33 ∧ bytes.length ≤ 431))

theorem v4_handshake_fields (bytes : List UInt8) :
    v4Auth 2 bytes = if handshakeFits bytes then
      (Authdata.vectorOf 32 (bytes.take 32)).map (fun id =>
        .handshake id ⟨((bytes.drop 34).take 64).toArray⟩ ⟨((bytes.drop 98).take 33).toArray⟩
          ⟨(bytes.drop 131).toArray⟩)
      else none := by
  by_cases short : bytes.length < 34
  · rw [handshake_short bytes short, if_neg (fun h => Nat.not_le_of_lt (by omega) h.1)]
  have sig : 32 < bytes.length := by omega
  have key : 33 < bytes.length := by omega
  have peeled : bytes.drop 32 = bytes[32] :: bytes[33] :: bytes.drop 34 := by
    rw [List.drop_eq_getElem_cons sig, List.drop_eq_getElem_cons key]
  rw [v4_handshake bytes (bytes.drop 34) bytes[32] bytes[33] peeled]
  have equivalent :
      (bytes[32] = 64 ∧ bytes[33] = 33 ∧ 97 ≤ (bytes.drop 34).length ∧ (bytes.drop 34).length ≤ 397) ↔
      handshakeFits bytes := by
    unfold handshakeFits
    rw [getElem?_pos bytes 32 sig, getElem?_pos bytes 33 key, List.length_drop]
    simp only [Option.some.injEq]
    constructor
    · rintro ⟨signature, publicKey, minimum, maximum⟩
      exact ⟨by omega, signature, publicKey, by omega⟩
    · rintro ⟨minimum, signature, publicKey, maximum⟩
      exact ⟨signature, publicKey, by omega, by omega⟩
  by_cases accepted : handshakeFits bytes
  · rw [if_pos accepted, if_pos (equivalent.mpr accepted)]
    simp only [List.drop_drop]
  · rw [if_neg accepted, if_neg (fun h => accepted (equivalent.mp h))]

theorem handshake_field_lengths {bytes : List UInt8} (h : handshakeFits bytes) :
    (bytes.take 32).length = 32 ∧ ((bytes.drop 34).take 64).length = 64 ∧
      ((bytes.drop 98).take 33).length = 33 ∧ (bytes.drop 131).length = bytes.length - 131 := by
  have lower := h.1
  simp only [List.length_take, List.length_drop]
  exact ⟨Nat.min_eq_left (by omega), Nat.min_eq_left (by omega), Nat.min_eq_left (by omega), trivial⟩


theorem handshake_moves (fit : handshakeFits data) :
    AuthMove .sender data (data.take 32) 40 0 ∧
    AuthMove .signature data ((data.drop 34).take 64) 96 34 ∧
    AuthMove .ephemeral data ((data.drop 98).take 33) 160 98 := by
  obtain ⟨sender, signature, key, _⟩ := handshake_field_lengths fit
  refine ⟨⟨rfl, rfl, ?_, ?_, by decide, by omega⟩, ⟨rfl, rfl, ?_, ?_, by decide, by omega⟩,
    ⟨rfl, rfl, ?_, ?_, by decide, by omega⟩⟩
  · rw [sender]; rfl
  · rw [sender, List.drop_zero]
  · rw [signature]; rfl
  · rw [signature]
  · rw [key]; rfl
  · rw [key]

end Discv5.PacketDecode.RISCV64
