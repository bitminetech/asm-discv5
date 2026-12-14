import ImportedProofs.Discv5PacketDecode.RISCV64.TempFrame
import ImportedProofs.Discv5PacketDecode.RISCV64.MaskRun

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

variable {t : CPU} {ready final : RegisterMachine}

theorem copy_temp (entry : Entry linked initial packet node) (live : Live linked initial packet s)
    (dst : s.reg 10 = frameBase initial + 136#64) (count : (s.reg 12).toNat ≤ 496)
    (result : CopyResult (copyProfile linked) layout ordinary
      (enteredState linked 138 s) t ready final)
    (raw : ∀ a, t.mem.rawPerm a = s.mem.rawPerm a) :
    TempFrame initial s t := by
  have stable (a : Addr) (away : ¬ Temp initial a) : t.mem.read8 a = s.mem.read8 a := by
    apply result.outside
    intro i hi hit
    rw [entered_reg _ _ _ 12 (by decide)] at hi
    rw [entered_reg _ _ _ 10 (by decide), dst, BitVec.add_assoc] at hit
    apply away
    rw [hit, show (136#64 : Addr) = BitVec.ofNat 64 136 from rfl, ← BitVec.ofNat_add]
    exact frame_temp entry _ (by omega) (by omega)
  have kept (a : Addr) (h : (savedBuffer initial).Contains a) : t.mem.cells a = s.mem.cells a :=
    cell_of_readable (live.reads a 1 (entry.stackAccess.bytes a (saved_inside_stack entry h)))
      (raw a) (stable a (fun active => active.2 h))
  exact ⟨result.permission, raw_perm_read_carry raw (fun a => (result.permission a).symm), stable, kept,
    CopyResult.preserved_register result 2 (by decide) (by decide),
    CopyResult.preserved_register result 18 (by decide) (by decide),
    CopyResult.preserved_register result 19 (by decide) (by decide),
    CopyResult.preserved_register result 20 (by decide) (by decide),
    CopyResult.preserved_register result 21 (by decide) (by decide)⟩

theorem mask_live (entry : Entry linked initial packet node) (live : Live linked initial packet s)
    (large : 16 ≤ packet.bytes.size) (pc : s.pc = resumePC linked 68)
    (encoded : EncodedByteList s.mem (initial.reg 10) packet)
    (iv : Bytes s.mem (initial.reg 12) (packetIV packet.bytes large).toList)
    (result : CopyResult (copyProfile linked) layout ordinary
      (maskChild linked s packet.bytes.size) t ready final)
    (raw : ∀ a, t.mem.rawPerm a = (maskPreCopy s packet.bytes.size).mem.rawPerm a) :
    Live linked initial packet t ∧ Bytes t.mem (initial.reg 12) (packetIV packet.bytes large).toList := by
  obtain ⟨_, _, dst, _, n, _⟩ := mask_pre_copy entry large pc (live.loaded entry) live.rights
    live.length live.stack live.payload encoded
  have setup := mask_setup_frame entry live large pc
  unfold maskChild at result
  generalize maskPreCopy s packet.bytes.size = args at dst n setup raw result
  have bound : (args.reg 12).toNat ≤ 496 := by rw [n, mask_input_length]; exact Nat.min_le_left _ _
  have before := live.extend entry setup
  have copied := copy_temp entry before dst bound result raw
  have fit : (packetIV packet.bytes large).toList.length ≤ 1064 := by simp
  exact ⟨before.extend entry copied, copied.header_bytes entry fit (setup.header_bytes entry fit iv)⟩

end Discv5.PacketDecode.RISCV64
