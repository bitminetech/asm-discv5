import ImportedProofs.Discv5PacketDecode.RISCV64.MaskCopyStage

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
set_option maxHeartbeats 500000

open Discv5.Reseed.RISCV64 (SamePermission)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)

variable {linked : LinkedImage} {initial s : CPU} {packet : ByteList} {node : NodeId}
  {layout : TranslatedMemory} {ordinary : Addr → Prop} {start m : RegisterMachine}
  {placement : Placement}

theorem wrapper_outside_stack (entry : Entry linked initial packet node)
    (loaded : WrapperLoaded linked (linkedAddress linked) s.mem)
    {out : CPU} (stable : ∀ p, ¬ (stackBuffer initial).Contains p → out.mem.cells p = s.mem.cells p) :
    WrapperLoaded linked (linkedAddress linked) out.mem := by
  intro i fit
  have small : i < fetchExtent := by rw [image_extent] at fit; exact Nat.lt_trans fit (by decide)
  have cell := caller_region_contains_offset (imageRegion linked) (image_fits linked) i small
  have away : ¬ (stackBuffer initial).Contains (linkedAddress linked + BitVec.ofNat 64 i) :=
    fun hit => entry.exclusive _ (.inr hit) (.inr (.inr (.inr (.inr (.inl cell)))))
  exact (read8_of_cell _ (stable _ away)).trans (loaded i fit)

def maskChild (linked : LinkedImage) (s : CPU) (n : Nat) : CPU :=
  enteredState linked 138 (maskPreCopy s n)

theorem mask_descriptor_result {ready final : RegisterMachine} {out : CPU}
    (sp : s.reg 2 = frameBase initial)
    (length : (clamped s packet.bytes.size).reg 5 = BitVec.ofNat 64 (maskInputValue packet.bytes).bytes.size)
    (source : Bytes (maskPreCopy s packet.bytes.size).mem
      ((maskPreCopy s packet.bytes.size).reg 11) (masked packet.bytes))
    (count : ((maskPreCopy s packet.bytes.size).reg 12).toNat = (maskInputValue packet.bytes).bytes.size)
    (result : CopyResult (copyProfile linked) layout ordinary
      (maskChild linked s packet.bytes.size) out ready final) :
    EncodedByteList out.mem (frameBase initial + 112#64) (maskInputValue packet.bytes) ∧
    out.mem.read64 (frameBase initial + 632#64) = 520#64 := by
  have stack := (clamped_preserves s packet.bytes.size 2 (by decide) (by decide)).trans sp
  unfold maskChild at result
  unfold maskPreCopy at result source count
  generalize clamped s packet.bytes.size = q at stack length source count result
  have desc := descriptor_shape q
  generalize descriptorArgs q = args at source count desc result
  have mem := desc.2.2.2.2.2.2.2.2
  rw [mem, desc.2.1] at source
  rw [← stack]
  exact mask_copied_descriptor (packet := packet.bytes) (s := q)
    (args := enteredState linked 138 args) length source
    ((entered_reg linked 138 args 10 (by decide)).trans desc.1)
    ((entered_reg linked 138 args 11 (by decide)).trans desc.2.1)
    ((congrArg BitVec.toNat (entered_reg linked 138 args 12 (by decide))).trans count)
    (show (enteredState linked 138 args).mem = _ from mem) result

end Discv5.PacketDecode.RISCV64
