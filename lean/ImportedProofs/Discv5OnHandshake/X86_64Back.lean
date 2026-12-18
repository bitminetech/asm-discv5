import ImportedProofs.Discv5OnHandshake.X86_64Call
import ImportedProofs.Discv5OnHandshake.X86_64OpenSerial
import ImportedProofs.Discv5OnHandshake.OpenStable

namespace Discv5.OnHandshake.X86_64
open SendMessage (Layout)
open OnMessagePacket (callSP resumeSP saveDepth resume_call)

set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

structure Back (s t : X86.Cpu) : Prop where
  pc : t.rip = NodeAdd.X86_64.continuation s
  sp : t.regs.rsp = s.regs.rsp + 8#64
  live : t.ms = none
  work : t.regs.r15 = s.regs.r15
  state : t.regs.r12 = s.regs.r12
  slot : t.regs.rbx = s.regs.rbx
  key : t.regs.rbp = s.regs.rbp
  flag : t.regs.r14 = s.regs.r14
  sender : t.regs.r13 = s.regs.r13

variable {s t : X86.Cpu} {l : Layout} {base : Word} {q : Pointers} {port : Port}

structure Resume (base : Word) (l : Layout) (q : Pointers) (port : Port) (t : X86.Cpu) : Prop where
  pc : t.rip = (sitePC base (resumeSite port))
  sp : t.regs.rsp = (resumeSP l)
  live : t.ms = none
  ctx : Context q t

theorem Back.resume (abi : Back s t) (arch : l.isa = .x86_64)
    (entry : AtChild base l q port s) : Resume base l q port t := by
  refine ⟨abi.pc.trans entry.link,?_,abi.live,
    ⟨⟨abi.work.trans entry.args.1.work,abi.state.trans entry.args.1.state,
      abi.slot.trans entry.args.1.slot,abi.key.trans entry.args.1.key,
      abi.flag.trans entry.args.1.flag⟩,abi.sender.trans entry.args.1.sender⟩⟩
  have bytes : l.linkBytes = 8 := by simp [Layout.linkBytes,PacketEncode.Frame.linkSize,arch]
  rw [abi.sp,entry.sp,callSP,resumeSP,bytes,BitVec.ofNat_add,← BitVec.sub_sub]
  exact BitVec.sub_add_cancel _ _

theorem AtChild.ptr (start : AtChild base l q port s)
    (arch : l.isa = .x86_64) : s.regs.rsp = l.sp - 64#64 := by
  rw [start.sp]
  simp [callSP,saveDepth,Layout.linkBytes,PacketEncode.Frame.linkSize,arch]

theorem decrypt_back (abi : MessageDecrypt.X86_64.Returned s t) : Back s t :=
  ⟨abi.pc,abi.stack,abi.live,abi.saved .r15 (by simp [MessageDecrypt.X86_64.restoreOrder]),abi.saved .r12 (by simp [MessageDecrypt.X86_64.restoreOrder]),
    abi.saved .rbx (by simp [MessageDecrypt.X86_64.restoreOrder]),abi.saved .rbp (by simp [MessageDecrypt.X86_64.restoreOrder]),abi.saved .r14 (by simp [MessageDecrypt.X86_64.restoreOrder]),
    abi.saved .r13 (by simp [MessageDecrypt.X86_64.restoreOrder])⟩

end Discv5.OnHandshake.X86_64
