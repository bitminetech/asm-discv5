import ImportedProofs.Discv5PacketDecode.RISCV64.IVFrame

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
set_option maxHeartbeats 5500000

open Discv5.Reseed.RISCV64 (SamePermission)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)

variable {linked : LinkedImage} {initial s : CPU} {packet : ByteList} {node : NodeId}
  {layout : TranslatedMemory} {ordinary : Addr → Prop} {start m : RegisterMachine}
  {placement : Placement}

theorem iv_node_pointers (v : CPU) :
    (ivArgs v).reg 18 = v.reg 18 ∧ (ivArgs v).reg 19 = v.reg 19 := by
  simp only [ivArgs, ivInstructions, run, List.foldl_cons, List.foldl_nil, Instruction.step,
    reg_put, reg_advance]
  simp (config := {decide := true})

theorem iv_locals {ready final : RegisterMachine} {out : CPU}
    (entry : Entry linked initial packet node)
    (result : CopyResult (copyProfile linked) layout ordinary
      (enteredState linked 68 (initialIVState linked initial packet.bytes.size)) out ready final) :
    out.reg 18 = initial.reg 11 ∧ out.reg 19 = initial.reg 12 := by
  obtain ⟨_, _, _, _, _, key, iv, _⟩ := length_stage entry
  obtain ⟨key', iv'⟩ := iv_node_pointers (afterLength linked initial packet.bytes.size)
  exact ⟨(CopyResult.preserved_register result 18 (by decide) (by decide)).trans (key'.trans key),
    (CopyResult.preserved_register result 19 (by decide) (by decide)).trans (iv'.trans iv)⟩

end Discv5.PacketDecode.RISCV64
