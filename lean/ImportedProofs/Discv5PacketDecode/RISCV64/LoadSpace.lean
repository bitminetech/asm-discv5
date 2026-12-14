import ImportedProofs.Discv5PacketDecode.RISCV64.ReachMove
import ImportedProofs.Discv5PacketDecode.RISCV64.ReachHandshake
import ImportedProofs.Discv5PacketDecode.RISCV64.SequenceResult
import ImportedProofs.Discv5PacketDecode.RISCV64.LoadBECall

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

open Discv5.ChallengeNew.RISCV64 (NativePrefix ScopedPrefix peer_native_effects history_footprint)

variable {plan : Timeline layout ordinary} {tick : Nat} {stop : Addr}
  {last final : RegisterMachine} {peer : Option (PeerWrite layout ordinary)}
  {peers : List (Option (PeerWrite layout ordinary))} {ops : List instruction} {sites' : List Site}

open Discv5.Reseed.RISCV64 (readView)
open Discv5.LoadBE.RISCV64 (LinuxBoundary LoadedImage textRegion byteLoan)

structure LoadPlatform (layout : TranslatedMemory) (ordinary : Addr → Prop) (linked : LinkedImage)
    (initial : CPU) (start : RegisterMachine) : Prop where
  loaded : LoadedImage (readView initial.mem layout.observed layout.observed) (loadBEAddress linked)
  exec : ∀ offset width, offset + width ≤ Discv5.LoadBE.Image.riscv64Bytes.length →
    initial.mem.canExec (loadBEAddress linked + BitVec.ofNat 64 offset) width = true
  ram : ∀ ready q, SystemRegistersAgree start ready → RAMFrame ordinary start ready →
    VirtualState layout ready q →
    LinuxBoundary (readView q.mem layout.observed layout.observed) ready
      (textRegion (loadBEAddress linked)) (byteLoan (authBase initial + 16#64) 8)

theorem load_text (platform : LoadPlatform layout ordinary linked initial start)
    (live : Live linked initial packet s) :
    LoadedImage (readView s.mem layout.observed layout.observed) (loadBEAddress linked) := by
  intro i fit
  have hit := span_offset (load_be_extent linked) (i := i) fit
  exact (live.shared _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl hit)))))))).trans
    (platform.loaded i fit)

theorem load_continuation (env : Deployment layout ordinary placement linked initial packet start) :
    layout.observed (resumePC linked loadBESite) := by
  apply (env.observed _).mpr
  refine .inl (.inr (.inr (.inr (.inr (.inl ?_)))))
  rw [resumePC, callPC, BitVec.add_assoc]
  exact caller_region_contains_offset _ (image_fits linked) 414 (by change 414 < fetchExtent; decide)

theorem sequence_valid (entry : Entry linked initial packet node) :
    (byteLoan (authBase initial + 16#64) 8).Valid := by
  rw [authBase, clearBase, BitVec.add_assoc, BitVec.add_assoc]
  exact (stack_slice (n := 8) entry 695 (by decide)).valid

end Discv5.PacketDecode.RISCV64
