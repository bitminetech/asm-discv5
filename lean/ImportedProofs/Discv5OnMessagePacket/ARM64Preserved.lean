import ImportedProofs.Discv5OnMessagePacket.ARM64Start
import ImportedProofs.Discv5OnMessagePacket.ARM64RenewRun
import ImportedProofs.Discv5OnMessagePacket.ARM64Join
import ImportedProofs.Discv5OnMessagePacket.ARM64Call
import ImportedProofs.Discv5OnPing.ARM64Exit
import ImportedProofs.Discv5PacketEncode.ARM64Platform

namespace Discv5.OnMessagePacket.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open PacketEncode (SameBytes)

open PacketEncode.ARM64 (fixedRegs platform_of_kept)
open Discv5.Bucket.ARM64 (pushed)

variable {s t : State} {base : Address}

theorem start_fixed : fixedRegs (pushed s 6) = fixedRegs s := rfl

theorem call_fixed (port : Port) :
    fixedRegs (callState base s port) = fixedRegs s := by cases port <;> rfl

theorem session_fixed (value : Address) :
    fixedRegs (noSessionState base value s) = fixedRegs s := rfl

theorem tag_fixed (value : Address) :
    fixedRegs (badTagState base value s) = fixedRegs s := rfl

theorem slot_fixed (value : Address) :
    fixedRegs (hasSlotState base value (keepSlotState base s)) = fixedRegs s := rfl

theorem stamp_fixed (slot now : Address) :
    fixedRegs (updateStamp base slot now s) = fixedRegs s := rfl

theorem join_fixed (dest : Address) :
    fixedRegs (s.setPC dest) = fixedRegs s := rfl

theorem finish_packet {initial s : State} {l : Layout} {d : SendMessage.Input}
    (valid : l.Valid d) (arch : l.isa = .arm64) (origin : initial.sp = l.sp)
    (entry : SaveEntry initial)
    (pc : Cursor initial 48 s) (sp : s.sp = resumeSP l)
    (keep : SameBytes (pushed initial 6).mem s.mem (OnMessagePacket.saves l))
    (fixed : fixedRegs s = fixedRegs initial)
    (host : ExitHost initial s) :
    ∃ t, Replay initial.pc (continuation initial) s (finishTrace initial) t ∧
      t.mem = s.mem ∧ t.readReg64 .x0 = s.readReg64 .x0 ∧ OnPing.ARM64.Returned initial t := by
  obtain ⟨t,path,pc',sp',live,mem,ret,saved,reserved,machine⟩ :=
    leave_packet valid arch origin entry pc sp keep host
  exact ⟨t,path,mem,ret,pc',sp',live,saved,
    (platform_of_kept machine reserved).trans fixed⟩

end Discv5.OnMessagePacket.ARM64
