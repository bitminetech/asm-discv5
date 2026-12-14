import ImportedProofs.Discv5PacketDecode.RISCV64.ReturnLink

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

def span (a : Addr) (n : Nat) : Region := ⟨a,n⟩

structure CopySpace (linked : LinkedImage) (initial : CPU) (packet : ByteList)
    (src dst : Addr) (n : Nat) : Prop where
  input : (span src n).Valid
  output : (span dst n).Valid
  source : ∀ a, (span src n).Contains a → (scope linked initial packet.size).protected a
  target : ∀ a, (span dst n).Contains a → (scope linked initial packet.size).exclusive a
  apart : (span src n).Disjoint (span dst n)

structure Deployment (layout : TranslatedMemory) (ordinary : Addr → Prop) (placement : Placement)
    (linked : LinkedImage) (initial : CPU) (packet : ByteList) (m : RegisterMachine) : Prop where
  platform : PeerPlatform layout ordinary m initial
  view : VirtualState layout m initial
  observed : ∀ a, layout.observed a ↔ (scope linked initial packet.size).protected a
  owned : ∀ a, (scope linked initial packet.size).exclusive a → layout.owned (layout.backing a)
  writable : ∀ a, layout.owned a → ∃ q, (scope linked initial packet.size).exclusive q ∧ layout.backing q = a
  unique : ∀ a, (scope linked initial packet.size).exclusive a →
    ∀ q, layout.observed q → layout.backing q = layout.backing a → q = a
  mapping : ∀ a, placement.physical a = layout.backing a
  ordinaryRAM : ∀ a, ordinary a → placement.ordinary a
  continuation : ∀ k ∈ copySites, placement.executable (resumePC linked k)
  copyText : ∀ i : Fin Discv5.Copy.RISCV64.imageBytes.length,
    initial.mem.read8 (copyAddress linked + BitVec.ofNat 64 i.val) = Discv5.Copy.RISCV64.imageBytes[i.val]
  ram : ∀ ready, SystemRegistersAgree m ready → RAMFrame ordinary m ready →
    ∀ s d width, CopySpace linked initial packet s d width →
      Discv5.Copy.RISCV64.LinuxBoundary placement ready (codeRegion (copyAddress linked))
        (span s width) (span d width)

theorem Deployment.copy_loaded (env : Deployment layout ordinary placement linked initial packet start)
    (view : VirtualState layout m s)
    (stable : ∀ a, (scope linked initial packet.size).shared a → s.mem.read8 a = initial.mem.read8 a) :
    Discv5.Copy.RISCV64.CodeLoaded placement (copyAddress linked) m := by
  intro i
  have held := span_offset (copy_extent linked).1 (i := i.val) (by exact i.isLt)
  have shared : (scope linked initial packet.size).shared (copyAddress linked + BitVec.ofNat 64 i.val) :=
    .inr (.inr (.inr (.inr (.inr (.inl held)))))
  unfold Discv5.Copy.RISCV64.virtualMemory
  rw [env.mapping]
  exact (view.ram _ ((env.observed _).mpr (.inl shared))).trans ((stable _ shared).trans (env.copyText i))

theorem copy_spans (view : VirtualState layout m s)
    (source : s.reg 11 = src) (target : s.reg 10 = dst) (length : (s.reg 12).toNat = n) :
    Discv5.Copy.RISCV64.input m = span src n ∧ output m = span dst n := by
  obtain ⟨dest, input, width, _⟩ := Discv5.Random.RISCV64.native_copy_registers view
  have size : (Discv5.Copy.RISCV64.count m).toNat = n := width.trans length
  rw [Discv5.Copy.RISCV64.input, output, input, dest, source, target, size]
  exact ⟨rfl, rfl⟩

end Discv5.PacketDecode.RISCV64
