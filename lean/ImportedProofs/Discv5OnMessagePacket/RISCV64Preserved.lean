import ImportedProofs.Discv5OnMessagePacket.RISCV64Start
import ImportedProofs.Discv5OnMessagePacket.RISCV64RenewRun
import ImportedProofs.Discv5OnMessagePacket.RISCV64Join
import ImportedProofs.Discv5OnMessagePacket.RISCV64Call
import ImportedProofs.Discv5OnPing.RISCV64Exit
import ImportedProofs.Discv5PacketEncode.RISCV64Platform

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

open PacketEncode.RISCV64 (fixedRegs ramView)
open Discv5.Bucket.RISCV64 (pushState word_regs)

variable {s t : Machine} {base : Address}

theorem frame_fixed {p : Placement} (frame : Frame p s t) : fixedRegs t = fixedRegs s :=
  Prod.ext (frame.stable.1.registers .x3 rfl) (frame.stable.1.registers .x4 rfl)

theorem kept_fixed (keep : Kept s t) : fixedRegs t = fixedRegs s :=
  Prod.ext (keep.registers .x3 rfl) (keep.registers .x4 rfl)

theorem start_fixed {p : Placement} (entry : SaveEntry p s base) :
    fixedRegs (pushState p s base 13) = fixedRegs s := frame_fixed (setup entry).2

theorem stamp_fixed (p : Placement) (slot now : Address) :
    fixedRegs (updateStamp p base slot now s) = fixedRegs s := by
  simp (disch := decide) only [fixedRegs,updateStamp,refreshState,storedWord,read_put_other,
    word_regs,tickState,loadNowState,advance_other]

theorem join_fixed (dest : Address) :
    fixedRegs (branchState s dest) = fixedRegs s := by
  simp (disch := decide) only [fixedRegs,branchState,read_put_other]

theorem finish_packet {p : Placement} {base : Address} {initial s : Machine} {l : Layout} {d : SendMessage.Input}
    (valid : l.Valid d) (arch : l.isa = .riscv64) (origin : stackPointer initial = l.sp)
    (entry : SaveEntry p initial base)
    (distinct : DistinctSlots p initial)
    (pc : s.regs.get? .PC = some (base + 150#64))
    (sp : s.regs.get? .x2 = some (resumeSP l))
    (keep : SameBytes (ramView p (pushState p initial base 13)) (ramView p s) (OnMessagePacket.saves l))
    (fixed : fixedRegs s = fixedRegs initial)
    (host : ExitHost p initial s base) :
    ∃ t, BodyReplay base (link initial) s (exitTrace initial base) t ∧
      Frame p s t ∧ t.mem = s.mem ∧ t.regs.get? .x10 = s.regs.get? .x10 ∧ OnPing.RISCV64.Returned initial t := by
  obtain ⟨t,path,frame,mem,pc',ret,sp',saved⟩ :=
    leave_packet valid arch origin entry distinct pc sp keep host
  exact ⟨t,path,frame,mem,ret,pc',sp',saved,
    (frame_fixed frame).trans fixed⟩

end Discv5.OnMessagePacket.RISCV64
