import ImportedProofs.Discv5OnMessagePacket.RISCV64Call
import ImportedProofs.Discv5OnMessagePacket.RISCV64Lookup
import ImportedProofs.Discv5OnMessagePacket.RISCV64ChallengeRun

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


structure Back (s t : Machine) : Prop where
  pc : t.regs.get? .PC = s.regs.get? .x1
  sp : t.regs.get? .x2 = s.regs.get? .x2
  work : t.regs.get? .x26 = s.regs.get? .x26
  sender : t.regs.get? .x9 = s.regs.get? .x9
  endpoint : t.regs.get? .x18 = s.regs.get? .x18
  slot : t.regs.get? .x19 = s.regs.get? .x19

variable {s t : Machine} {l : Layout} {base slot : Address} {port : Port}

structure Resume (base : Address) (l : Layout) (slot : Address) (port : Port) (t : Machine) : Prop where
  pc : t.regs.get? .PC = some (sitePC base (resumeSite port))
  sp : t.regs.get? .x2 = some (resumeSP l)
  ctx : Context l.scratch.base t
  retained : port.retainsSlot = true → t.regs.get? .x19 = some (slot)

theorem Back.resume (abi : Back s t)
    (arch : l.isa = .riscv64) (entry : AtChild base l slot port s) :
    Resume base l slot port t := by
  have ptr : callSP l = resumeSP l := by
    exact (resume_call (l := l) (by rw [arch]; decide)).1.symm
  refine ⟨abi.pc.trans entry.link,?_,
    ⟨abi.work.trans entry.args.1.workReg,abi.sender.trans entry.args.1.sender,
      abi.endpoint.trans entry.args.1.endpoint⟩,fun h => abi.slot.trans (entry.args.2.2 h)⟩
  rw [abi.sp,entry.sp,ptr]

theorem scan_back {addr : Address} (ret : s.regs.get? .x1 = some addr)
    (abi : SessionFind.RISCV64.ABI s t) : Back s t := by
  obtain ⟨pc,sp,regs,_⟩ := abi
  refine ⟨?_,sp,regs 11 (by decide),regs 2 (by decide),regs 3 (by decide),regs 4 (by decide)⟩
  rw [pc,link,ret]
  rfl

end Discv5.OnMessagePacket.RISCV64
