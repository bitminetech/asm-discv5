import ImportedProofs.Discv5PacketDecode.RISCV64.Slices
import ImportedProofs.Discv5PacketDecode.RISCV64.HandshakeResult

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

open Discv5.Baseline (Region)
open Discv5.Copy.RISCV64 (codeRegion output pointer sourcePointer)
open Discv5.LoadBE.RISCV64 (textRegion byteLoan)
variable {offset n : Nat} {src dst : Addr}
open EthLibPacket.Networking.Discv5 (Authdata PROTOCOL_ID mask)
variable {iv' : Block} {flag : UInt8} {nonce : Vector UInt8 12} {data assoc : List UInt8}
  {count : Nat}
theorem iv_space (entry : Entry linked initial packet node) (large : 16 ≤ packet.bytes.size) :
    CopySpace linked initial packet (initial.reg 10 + BitVec.ofNat 64 packet.offset) (initial.reg 12) 16 := by
  obtain ⟨_,_,_, enough⟩ := entry.packetLayout
  have input := slice_valid (n := 16) entry.packetAccess.valid packet.offset
    (by change packet.offset + 16 ≤ packet.size; omega)
  have header := slice_valid (n := 16) entry.headerAccess.valid 0 (by change 0 + 16 ≤ 1064; decide)
  rw [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] at header
  exact ⟨input.valid, header.valid, fun a h => .inl (.inl (input.inside a h)),
    fun a h => .inl (header.inside a h),
    fun a h k => entry.exclusive a (.inl (header.inside a k)) (.inl (input.inside a h))⟩

theorem mask_space (entry : Entry linked initial packet node) (large : 16 ≤ packet.bytes.size) :
    CopySpace linked initial packet (initial.reg 10 + BitVec.ofNat 64 (packet.offset + 16))
      (frameBase initial + 136#64) (maskInputValue packet.bytes).bytes.size := by
  obtain ⟨_,_,_, enough⟩ := entry.packetLayout
  rw [mask_input_length]
  let width := min 496 (packet.bytes.size - 16)
  have input := slice_valid (n := width) entry.packetAccess.valid (packet.offset + 16)
    (by change packet.offset + 16 + width ≤ packet.size; unfold width; omega)
  have stack := stack_slice (n := width) entry 136 (by unfold width; omega)
  exact ⟨input.valid, stack.valid, fun a h => .inl (.inl (input.inside a h)),
    fun a h => .inr (stack.inside a h),
    fun a h k => entry.exclusive a (.inr (stack.inside a k)) (.inl (input.inside a h))⟩

theorem associated_iv_space (entry : Entry linked initial packet node) :
    CopySpace linked initial packet (initial.reg 12) (initial.reg 12 + 552#64) 16 := by
  have src := slice_valid (n := 16) entry.headerAccess.valid 0 (by change 0 + 16 ≤ 1064; decide)
  rw [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] at src
  have dst := slice_valid (n := 16) entry.headerAccess.valid 552 (by change 552 + 16 ≤ 1064; decide)
  refine ⟨src.valid, dst.valid, fun a h => .inr (.inl (src.inside a h)),
    fun a h => .inl (dst.inside a h), ?_⟩
  intro a h k
  have bound : (initial.reg 12).toNat + 1064 ≤ 2^64 := entry.headerAccess.valid
  have low : (initial.reg 12 + 552#64).toNat ≤ a.toNat := k.1
  have high : a.toNat < (initial.reg 12).toNat + 16 := h.2
  rw [BitVec.toNat_add] at low
  change ((initial.reg 12).toNat + 552) % 2^64 ≤ _ at low
  omega

theorem auth_space (entry : Entry linked initial packet node) (i j : Nat)
    (source : i + n ≤ 473) (dest : j + n ≤ 1064) :
    CopySpace linked initial packet (authBase initial + BitVec.ofNat 64 i)
      (initial.reg 12 + BitVec.ofNat 64 j) n := by
  rw [authBase, BitVec.add_assoc, show (23#64 : Addr) = BitVec.ofNat 64 23 by rfl, ← BitVec.ofNat_add]
  exact clear_to_header entry (23 + i) j (by omega) dest

end Discv5.PacketDecode.RISCV64
