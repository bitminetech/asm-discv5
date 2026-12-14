import ImportedProofs.Discv5PacketDecode.RISCV64.IVResources
import ImportedProofs.Discv5PacketDecode.RISCV64.MaskDescriptorResult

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

structure TempFrame (initial s t : CPU) : Prop where
  rights : SamePermission s t
  reads : ReadCarry s.mem t.mem
  stable : ∀ a, ¬ Temp initial a → t.mem.read8 a = s.mem.read8 a
  saved : ∀ a, (savedBuffer initial).Contains a → t.mem.cells a = s.mem.cells a
  sp : t.reg 2 = s.reg 2
  key : t.reg 18 = s.reg 18
  header : t.reg 19 = s.reg 19
  payload : t.reg 20 = s.reg 20
  count : t.reg 21 = s.reg 21

variable {t : CPU}

theorem Live.extend (entry : Entry linked initial packet node)
    (a : Live linked initial packet s) (b : TempFrame initial s t) : Live linked initial packet t :=
  ⟨fun p => (a.rights p).trans (b.rights p), a.reads.trans b.reads,
    fun p h => (b.stable p (fun hit => entry.exclusive _ (.inr hit.1) h)).trans (a.shared p h),
    fun p h => (read8_of_cell p (b.saved p h)).trans (a.saves p h), b.sp.trans a.stack, b.key.trans a.node,
    b.header.trans a.header, b.payload.trans a.payload, (congrArg BitVec.toNat b.count).trans a.length⟩

theorem TempFrame.header_bytes (entry : Entry linked initial packet node)
    (b : TempFrame initial s t) {bytes : List UInt8} (fit : bytes.length ≤ 1064)
    (prev : Bytes s.mem (initial.reg 12) bytes) : Bytes t.mem (initial.reg 12) bytes := by
  intro i hi
  have h := caller_region_contains_offset (headerBuffer initial) entry.headerAccess.valid i (hi.trans_le fit)
  exact (b.stable _ (fun hit => entry.headerStack _ ⟨h, hit.1⟩)).trans (prev i hi)

theorem mask_setup_frame (entry : Entry linked initial packet node) (live : Live linked initial packet s)
    (large : 16 ≤ packet.bytes.size) (pc : s.pc = resumePC linked 68) :
    TempFrame initial s (maskPreCopy s packet.bytes.size) := by
  have start : s.pc = linkedAddress linked + 72#64 := by
    rw [pc, resumePC, callPC, BitVec.add_assoc]
    rfl
  have loaded := live.loaded entry
  have x := (sameExec live.rights _ _).trans entry.wrapperExec
  obtain ⟨clamp, next, _, memory⟩ :=
    clamp_after (linked := linked) (s := s) start live.length large loaded x
  have same := clamped_preserves s packet.bytes.size
  unfold maskPreCopy
  generalize clamped s packet.bytes.size = q at same clamp next memory ⊢
  have sp := (same 2 (by decide) (by decide)).trans live.stack
  have keep : SamePermission initial q := fun a => (live.rights a).trans (clamp.permissions a)
  have descriptor := (descriptor_executed (s := q) (linked := linked) next
    (by rw [memory]; exact loaded) (by rw [memory]; exact x) (descriptor_permitted entry sp keep)).1
  have path := clamp.append descriptor
  have stable (a : Addr) (away : ¬ Temp initial a) :
      (descriptorArgs q).mem.cells a = s.mem.cells a :=
    (descriptor_preserves entry sp descriptor a away).trans (congrArg (fun m : Memory => m.cells a) memory)
  obtain ⟨_, _, _, sp', key, hdr, data, count, _⟩ := descriptor_shape q
  exact ⟨path.permissions, path.read_carry, fun a h => read8_of_cell _ (stable a h),
    fun a h => stable a (fun hit => hit.2 h), sp'.trans (same 2 (by decide) (by decide)),
    key.trans (same 18 (by decide) (by decide)), hdr.trans (same 19 (by decide) (by decide)),
    data.trans (same 20 (by decide) (by decide)), count.trans (same 21 (by decide) (by decide))⟩

end Discv5.PacketDecode.RISCV64
