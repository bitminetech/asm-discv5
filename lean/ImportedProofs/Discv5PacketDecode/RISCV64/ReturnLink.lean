import ImportedProofs.Discv5PacketDecode.RISCV64.LeafSegment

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

theorem span_offset {region : Region} (valid : region.Valid) {i : Nat} (inside : i < region.size) :
    region.Contains (region.base + BitVec.ofNat 64 i) := by
  have fits : region.base.toNat + region.size ≤ 2 ^ 64 := valid
  have sum : region.base.toNat + i < 2 ^ 64 := by omega
  have index : i < 2 ^ 64 := by omega
  unfold Region.Contains
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt index, Nat.mod_eq_of_lt sum]
  exact ⟨by omega, by omega⟩

theorem copy_extent (linked : LinkedImage) :
    (codeRegion (copyAddress linked)).Valid ∧ (copyAddress linked).toNat % 4 = 0 := by
  unfold Region.Valid
  cases linked <;> decide +kernel

theorem copy_continuation {k : Nat} (here : k ∈ copySites) (linked : LinkedImage) :
    Sail.BitVec.access (resumePC linked k) 0 = 0#1 ∧
    ¬(codeRegion (copyAddress linked)).Contains (resumePC linked k) ∧
    callDestination linked k = copyAddress linked := by
  simp only [copySites, List.mem_cons, List.not_mem_nil, or_false] at here
  unfold Region.Contains
  rcases here with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases linked <;> decide +kernel

theorem Entry.back (entry : Entry linked initial packet node) : ReturnLink linked (initial.reg 1) := by
  refine ⟨?_, ?_, ?_, fun r h => entry.linkOutside (.inr (.inr (.inr ⟨r, h⟩)))⟩
  · intro site member eq
    have checked : ((sites linked).map (·.offset)).all (· < fetchExtent) = true := by
      cases linked <;> decide +kernel
    have bound := List.all_eq_true.mp checked _ (List.mem_map_of_mem member)
    apply entry.linkOutside
    rw [← eq]
    exact .inl (caller_region_contains_offset (imageRegion linked) (image_fits linked) site.offset
      (of_decide_eq_true bound))
  · intro site member eq
    have checked : (Discv5.Copy.RISCV64.sites.map (·.offset)).all (· < 20) = true := by decide +kernel
    have bound := List.all_eq_true.mp checked _ (List.mem_map_of_mem member)
    apply entry.linkOutside
    rw [← eq]
    exact .inr (.inl (span_offset (copy_extent linked).1 (i := site.offset) (of_decide_eq_true bound)))
  · intro i eq
    have checked : ∀ j, (loadBESitePlan j).offset < Discv5.LoadBE.Image.riscv64Bytes.length := by
      decide +kernel
    apply entry.linkOutside
    rw [← eq]
    exact .inr (.inr (.inl (span_offset (load_be_extent linked) (i := (loadBESitePlan i).offset) (checked i))))

end Discv5.PacketDecode.RISCV64
