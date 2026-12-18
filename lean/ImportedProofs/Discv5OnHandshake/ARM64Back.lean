import ImportedProofs.Discv5OnHandshake.ARM64Call
import ImportedProofs.Discv5OnHandshake.ARM64OpenSerial
import ImportedProofs.Discv5OnHandshake.OpenStable

namespace Discv5.OnHandshake.ARM64
open SendMessage (Layout)
open OnMessagePacket (callSP resumeSP saveDepth resume_call)

set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

structure Back (s t : Arm64.State) : Prop where
  pc : t.pc = s.readReg64 .lr
  sp : t.sp = s.sp
  live : t.status = .Running
  work : t.readReg64 (.gpr 28) = s.readReg64 (.gpr 28)
  state : t.readReg64 (.gpr 21) = s.readReg64 (.gpr 21)
  slot : t.readReg64 (.gpr 19) = s.readReg64 (.gpr 19)
  key : t.readReg64 (.gpr 20) = s.readReg64 (.gpr 20)
  flag : t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23)
  sender : t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22)

variable {s t : Arm64.State} {l : Layout} {base : Word} {q : Pointers} {port : Port}

structure Resume (base : Word) (l : Layout) (q : Pointers) (port : Port) (t : Arm64.State) : Prop where
  pc : t.pc = (sitePC base (resumeSite port))
  sp : t.sp = (resumeSP l)
  live : t.status = .Running
  ctx : Context q t

theorem Back.resume (abi : Back s t) (arch : l.isa = .arm64)
    (entry : AtChild base l q port s) : Resume base l q port t := by
  refine ⟨abi.pc.trans entry.link,?_,abi.live,
    ⟨⟨abi.work.trans entry.args.1.work,abi.state.trans entry.args.1.state,
      abi.slot.trans entry.args.1.slot,abi.key.trans entry.args.1.key,
      abi.flag.trans entry.args.1.flag⟩,abi.sender.trans entry.args.1.sender⟩⟩
  rw [abi.sp,entry.sp,(resume_call (l := l) (by rw [arch]; decide)).1]

theorem AtChild.ptr (start : AtChild base l q port s)
    (arch : l.isa = .arm64) : s.sp = l.sp - 96#64 := by
  rw [start.sp]
  simp [callSP,saveDepth,Layout.linkBytes,PacketEncode.Frame.linkSize,arch]

theorem decrypt_back (abi : Crypto.AES128CTR.ARM64.NativeReturn s t) : Back s t :=
  ⟨abi.pc,abi.stack,abi.running,abi.saved 11,abi.saved 4,abi.saved 2,abi.saved 3,abi.saved 6,abi.saved 5⟩

end Discv5.OnHandshake.ARM64
