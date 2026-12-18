import ImportedProofs.Discv5OnMessagePacket.X86_64Start
import ImportedProofs.Discv5OnMessagePacket.X86_64RenewRun
import ImportedProofs.Discv5OnMessagePacket.X86_64Join
import ImportedProofs.Discv5OnMessagePacket.X86_64Call
import ImportedProofs.Discv5OnPing.X86_64Exit
import ImportedProofs.Discv5PacketEncode.X86_64Platform

namespace Discv5.OnMessagePacket.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open PacketEncode (SameBytes)
open Crypto.X86_64 (byteView)

open PacketEncode.X86_64 (fixedRegs platform_of_kept)
open Crypto.X86_64 (byteView)

variable {s t : Cpu} {base : Address}

theorem start_fixed : fixedRegs (frameState s) = fixedRegs s := rfl

theorem launch_fixed (port : Port) : fixedRegs (launch base port s) = fixedRegs s := rfl

private theorem move_fixed (dst : GPR) (val pc : Address) :
    fixedRegs (movePC s dst val pc) = fixedRegs s := rfl

private theorem zero_fixed (dst : GPR) (pc : Address) :
    fixedRegs (ChallengeFind.X86_64.zeroRegister s dst pc) = fixedRegs s := rfl

theorem call_fixed (port : Port) :
    fixedRegs (callState base s port) = fixedRegs s := by
  unfold callState
  rw [launch_fixed]
  cases port <;>
    simp only [prepare,sessionArgsState,decryptArgsState,dispatchArgsState,probeArgsState,
      allocateArgsState,createArgsState,sendArgsState,move_fixed,zero_fixed]

theorem session_fixed (value : Address) :
    fixedRegs (noSessionState base value s) = fixedRegs s := rfl

theorem tag_fixed (value : Address) :
    fixedRegs (badTagState base value s) = fixedRegs s := rfl

theorem slot_fixed (value : Address) :
    fixedRegs (hasSlotState base value (keepSlotState base s)) = fixedRegs s := rfl

theorem stamp_fixed (slot now : Address) :
    fixedRegs (updateStamp base slot now s) = fixedRegs s := rfl

theorem join_fixed (dest : Address) :
    fixedRegs (s.setRip dest) = fixedRegs s := rfl

theorem finish_packet {initial s : Cpu} {l : Layout} {d : SendMessage.Input}
    (valid : l.Valid d) (arch : l.isa = .x86_64) (origin : initial.regs.rsp = l.sp)
    (entry : SaveEntry initial)
    (pc : Cursor initial 49 s) (sp : s.regs.rsp = resumeSP l)
    (keep : SameBytes (byteView (frameState initial).mem) (byteView s.mem) (OnMessagePacket.saves l))
    (fixed : fixedRegs s = fixedRegs initial)
    (host : ExitHost initial) :
    ∃ t, Replay initial.rip (continuation initial) s (finishTrace initial) t ∧
      t.mem = s.mem ∧ t.regs.rax = s.regs.rax ∧ OnPing.X86_64.Returned initial t := by
  obtain ⟨t,path,pc',sp',live,mem,ret,saved,machine⟩ :=
    leave_packet valid arch origin entry pc sp keep host
  exact ⟨t,path,mem,ret,pc',sp',live,saved,
    (platform_of_kept machine).trans fixed⟩

end Discv5.OnMessagePacket.X86_64
