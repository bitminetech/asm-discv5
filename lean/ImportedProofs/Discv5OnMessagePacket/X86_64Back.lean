import ImportedProofs.Discv5OnMessagePacket.X86_64Call
import ImportedProofs.Discv5OnMessagePacket.X86_64Lookup
import ImportedProofs.Discv5OnMessagePacket.X86_64ChallengeRun

namespace Discv5.OnMessagePacket.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open PacketEncode (SameBytes)
open Crypto.X86_64 (byteView)


structure Back (s t : Cpu) : Prop where
  pc : t.rip = continuation s
  sp : t.regs.rsp = s.regs.rsp + 8#64
  live : t.ms = none
  work : t.regs.r15 = s.regs.r15
  sender : t.regs.rbx = s.regs.rbx
  endpoint : t.regs.rbp = s.regs.rbp
  slot : t.regs.r12 = s.regs.r12

variable {s t : Cpu} {l : Layout} {base slot : Address} {port : Port}

structure Resume (base : Address) (l : Layout) (slot : Address) (port : Port) (t : Cpu) : Prop where
  pc : t.rip = sitePC base (resumeSite port)
  sp : t.regs.rsp = resumeSP l
  live : t.ms = none
  ctx : Context l.scratch.base t
  retained : port.retainsSlot = true → t.regs.r12 = slot

theorem Back.resume (abi : Back s t)
    (arch : l.isa = .x86_64) (entry : AtChild base l slot port s) :
    Resume base l slot port t := by
  have ptr : callSP l + 8#64 = resumeSP l := by
    simp [callSP,resumeSP,saveDepth,Layout.linkBytes,PacketEncode.Frame.linkSize,arch]
    exact (show ∀ x : BitVec 64, x - 64#64 + 8#64 = x - 56#64 from by intro x; bv_decide) _
  refine ⟨abi.pc.trans entry.link,?_,abi.live,
    ⟨abi.work.trans entry.args.1.workReg,abi.sender.trans entry.args.1.sender,
      abi.endpoint.trans entry.args.1.endpoint⟩,fun h => abi.slot.trans (entry.args.2.2 h)⟩
  rw [abi.sp,entry.sp,ptr]

theorem scan_back (live : s.ms = none) (abi : SessionFind.X86_64.ABI s t) :
    Back s t ∧ t.flags.df = s.flags.df := by
  obtain ⟨pc,sp,bx,bp,r12,_,_,r15,ms,df,_⟩ := abi
  exact ⟨⟨pc,sp,ms.trans live,r15,bx,bp,r12⟩,df⟩

end Discv5.OnMessagePacket.X86_64
