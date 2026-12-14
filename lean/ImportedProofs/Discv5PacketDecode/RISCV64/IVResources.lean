import ImportedProofs.Discv5PacketDecode.RISCV64.IVRegisters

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

structure Live (linked : LinkedImage) (initial : CPU) (packet : ByteList) (s : CPU) : Prop where
  rights : SamePermission initial s
  reads : ReadCarry initial.mem s.mem
  shared : ∀ a, (scope linked initial packet.size).shared a → s.mem.read8 a = initial.mem.read8 a
  saves : ∀ a, (savedBuffer initial).Contains a → s.mem.read8 a = (saveMemory initial).read8 a
  stack : s.reg 2 = frameBase initial
  node : s.reg 18 = initial.reg 11
  header : s.reg 19 = initial.reg 12
  payload : s.reg 20 = initial.reg 10 + BitVec.ofNat 64 packet.offset
  length : (s.reg 21).toNat = packet.bytes.size

theorem Live.loaded (entry : Entry linked initial packet node) (live : Live linked initial packet s) :
    WrapperLoaded linked (linkedAddress linked) s.mem := by
  intro i fit
  have small : i < fetchExtent := by rw [image_extent] at fit; exact Nat.lt_trans fit (by decide)
  have cell := caller_region_contains_offset (imageRegion linked) (image_fits linked) i small
  exact (live.shared _ (.inr (.inr (.inr (.inr (.inl cell)))))).trans (entry.loaded i fit)

theorem iv_live {ready final : RegisterMachine}
    (entry : Entry linked initial packet node) (size : 63 ≤ packet.bytes.size ∧ packet.bytes.size ≤ 1280)
    (result : CopyResult (copyProfile linked) layout ordinary
      (enteredState linked 68 (initialIVState linked initial packet.bytes.size)) s ready final)
    (raw : ∀ a, s.mem.rawPerm a = (initialIVState linked initial packet.bytes.size).mem.rawPerm a) :
    Live linked initial packet s ∧ EncodedByteList s.mem (initial.reg 10) packet := by
  obtain ⟨n, sp, payload, _, _, frozen, saves⟩ := iv_copy_next entry size result raw
  obtain ⟨key, iv⟩ := iv_locals entry result
  obtain ⟨path, _, memory, dst, _, count, _⟩ := initial_iv entry size
  have outside := iv_copy_outside dst count entry.headerAccess.valid result
  generalize initialIVState linked initial packet.bytes.size = args at path memory result raw outside
  have rights : SamePermission initial s := fun p => (path.permissions p).trans (result.permission p)
  have reads := path.read_carry.trans (raw_perm_read_carry raw (fun p => (result.permission p).symm))
  refine ⟨⟨rights, reads, ?_, fun a h => read8_of_cell a (saves a h), sp, key, iv, payload, n⟩, frozen⟩
  intro a shared
  have away : ¬(headerBuffer initial).Contains a :=
    fun h => entry.exclusive a (.inl h) shared
  have kept := outside a away
  rw [memory] at kept
  exact kept.trans (read8_of_cell _ (saveMemory_shared entry a shared))

end Discv5.PacketDecode.RISCV64
