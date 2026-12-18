import ImportedProofs.Discv5OnMessagePacket.RISCV64Back
import ImportedProofs.Discv5OnMessagePacket.RISCV64Serial
import ImportedProofs.Discv5OnMessagePacket.RISCV64SendRun
import ImportedProofs.Discv5OnMessagePacket.RISCV64MintRun
import ImportedProofs.Discv5OnMessagePacket.RISCV64Handle

namespace Discv5.OnMessagePacket.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open PacketEncode (SameBytes)
open PacketEncode.RISCV64 (ramView)


variable {s t : Machine}

open Crypto.RISCV64.SailPort (readGpr)

private theorem read1 (s : Machine) : readGpr s 1 = s.regs.get? .x1 := by
  change (s.regs.get? .x1).map id = _
  rw [Option.map_id]; rfl

private theorem read2 (s : Machine) : readGpr s 2 = s.regs.get? .x2 := by
  change (s.regs.get? .x2).map id = _
  rw [Option.map_id]; rfl

private theorem read26 (s : Machine) : readGpr s 26 = s.regs.get? .x26 := by
  change (s.regs.get? .x26).map id = _
  rw [Option.map_id]; rfl

private theorem read9 (s : Machine) : readGpr s 9 = s.regs.get? .x9 := by
  change (s.regs.get? .x9).map id = _
  rw [Option.map_id]; rfl

private theorem read18 (s : Machine) : readGpr s 18 = s.regs.get? .x18 := by
  change (s.regs.get? .x18).map id = _
  rw [Option.map_id]; rfl

private theorem read19 (s : Machine) : readGpr s 19 = s.regs.get? .x19 := by
  change (s.regs.get? .x19).map id = _
  rw [Option.map_id]; rfl

theorem decrypt_back (abi : MessageDecrypt.RISCV64.MachineABI s t) : Back s t := by
  obtain ⟨pc,sp,saved,_⟩ := abi
  refine ⟨pc.trans (read1 s),?_,?_,?_,?_,?_⟩
  · exact (read2 t).symm.trans (sp.trans (read2 s))
  · exact (read26 t).symm.trans ((saved 11 (by decide)).trans (read26 s))
  · exact (read9 t).symm.trans ((saved 2 (by decide)).trans (read9 s))
  · exact (read18 t).symm.trans ((saved 3 (by decide)).trans (read18 s))
  · exact (read19 t).symm.trans ((saved 4 (by decide)).trans (read19 s))

theorem mint_back (abi : Reseed.RISCV64.NativeABI s t) : Back s t := by
  obtain ⟨pc,sp,saved⟩ := abi
  refine ⟨pc.trans (read1 s),?_,?_,?_,?_,?_⟩
  · exact (read2 t).symm.trans (sp.trans (read2 s))
  · exact (read26 t).symm.trans
      ((saved (26,88) (by decide) (by decide)).trans (read26 s))
  · exact (read9 t).symm.trans
      ((saved (9,16) (by decide) (by decide)).trans (read9 s))
  · exact (read18 t).symm.trans
      ((saved (18,24) (by decide) (by decide)).trans (read18 s))
  · exact (read19 t).symm.trans
      ((saved (19,32) (by decide) (by decide)).trans (read19 s))

theorem send_back (abi : SendWhoareyou.RISCV64.Restored s t) : Back s t := mint_back abi

theorem dispatch_back {addr : Address} (ret : s.regs.get? .x1 = some addr)
    (abi : OnPing.RISCV64.Returned s t) : Back s t := by
  refine ⟨?_,abi.sp,abi.saved 11 (by decide),abi.saved 2 (by decide),
    abi.saved 3 (by decide),abi.saved 4 (by decide)⟩
  rw [abi.pc,link,ret]
  rfl

end Discv5.OnMessagePacket.RISCV64
