import ImportedProofs.Discv5OnMessagePacket.ARM64Call
import ImportedProofs.Discv5OnMessagePacket.ARM64Lookup
import ImportedProofs.Discv5OnMessagePacket.ARM64ChallengeRun

namespace Discv5.OnMessagePacket.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open PacketEncode (SameBytes)


structure Back (s t : State) : Prop where
  pc : t.pc = s.readReg64 .lr
  sp : t.sp = s.sp
  live : t.status = .Running
  work : t.readReg64 (.gpr 28) = s.readReg64 (.gpr 28)
  sender : t.readReg64 (.gpr 19) = s.readReg64 (.gpr 19)
  endpoint : t.readReg64 (.gpr 20) = s.readReg64 (.gpr 20)
  slot : t.readReg64 (.gpr 21) = s.readReg64 (.gpr 21)

variable {s t : State} {l : Layout} {base slot : Address} {port : Port}

structure Resume (base : Address) (l : Layout) (slot : Address) (port : Port) (t : State) : Prop where
  pc : t.pc = sitePC base (resumeSite port)
  sp : t.sp = resumeSP l
  live : t.status = .Running
  ctx : Context l.scratch.base t
  retained : port.retainsSlot = true → t.readReg64 (.gpr 21) = slot

theorem Back.resume (abi : Back s t)
    (arch : l.isa = .arm64) (entry : AtChild base l slot port s) :
    Resume base l slot port t := by
  have ptr : callSP l = resumeSP l := by
    exact (resume_call (l := l) (by rw [arch]; decide)).1.symm
  refine ⟨abi.pc.trans entry.link,?_,abi.live,
    ⟨abi.work.trans entry.args.1.workReg,abi.sender.trans entry.args.1.sender,
      abi.endpoint.trans entry.args.1.endpoint⟩,fun h => abi.slot.trans (entry.args.2.2 h)⟩
  rw [abi.sp,entry.sp,ptr]

theorem scan_back (live : s.status = .Running)
    (abi : t.pc = SessionFind.ARM64.returnPC s ∧ t.sp = s.sp ∧
      SessionFind.ARM64.keptMachine t = SessionFind.ARM64.keptMachine s ∧
      ∀ r, SessionFind.ARM64.preservedRegister r = true →
        t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) : Back s t := by
  obtain ⟨pc,sp,sys,regs⟩ := abi
  exact ⟨pc,sp,(congrArg State.status sys).trans live,regs 28 rfl,regs 19 rfl,regs 20 rfl,regs 21 rfl⟩

end Discv5.OnMessagePacket.ARM64
