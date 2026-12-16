import ImportedProofs.Discv5PacketEncode.X86_64WordFrame

namespace Discv5.PacketEncode.X86_64

open Crypto.Baseline (Address)
open X86
open Crypto.X86_64 (byteView byteView_read64)

set_option maxRecDepth 33000
set_option maxHeartbeats 2300000

variable {l : Layout} {f : Discv5.PacketEncode.Frame} {text : Address → Prop}

theorem aadList_frame (base : Address) (s : Cpu)
    (fit : Crypto.Baseline.Region.Valid ⟨(s.regs.rbx + 528#64),24⟩) :
    WriteFrame l f text (byteView s.mem) (byteView (aadListState base s).mem) ⟨(s.regs.rbx + 528#64),24⟩ := by
  have words := init_frame (l := l) (f := f) (text := text) s.mem (s.regs.rbx + 528#64) 536 (s.mem.readSize .q (s.regs.rsp + 2344#64)).toNat fit
  rw [BitVec.ofNat_toNat] at words
  simp only [BitVec.add_assoc] at words
  exact words

theorem plainList_frame (base : Address) (s : Cpu)
    (fit : Crypto.Baseline.Region.Valid ⟨(s.regs.rsp),24⟩) :
    WriteFrame l f text (byteView s.mem) (byteView (plainListState base s).mem) ⟨(s.regs.rsp),24⟩ := by
  have words := init_frame (l := l) (f := f) (text := text) s.mem (s.regs.rsp) 520 (s.regs.rax - 16#64).toNat fit
  rw [BitVec.ofNat_toNat] at words
  simp only [plainListState,plainList4,plainList3,plainList2,plainList1,BitVec.add_zero]
  exact words

theorem maskList_frame (base : Address) (s : Cpu)
    (fit : Crypto.Baseline.Region.Valid ⟨(s.regs.rsp + 520#64),24⟩) :
    WriteFrame l f text (byteView s.mem) (byteView (maskListState base s).mem) ⟨(s.regs.rsp + 520#64),24⟩ := by
  have words := init_frame (l := l) (f := f) (text := text) s.mem (s.regs.rsp + 520#64) 520 0 fit
  simp only [BitVec.add_assoc] at words
  exact words

theorem wireList_frame (base : Address) (s : Cpu)
    (fit : Crypto.Baseline.Region.Valid ⟨(s.regs.r14),24⟩) :
    WriteFrame l f text (byteView s.mem) (byteView (wireListState base s).mem) ⟨(s.regs.r14),24⟩ := by
  have words := publish_frame (l := l) (f := f) (text := text) s.mem (s.regs.r14) ((s.mem.writeSize .q (s.regs.r14 + 8#64) 24#64).readSize .q (s.regs.rsp + 2352#64)).toNat fit
  rw [BitVec.ofNat_toNat] at words
  exact words

theorem cipherList_frame (base : Address) (s : Cpu)
    (fit : Crypto.Baseline.Region.Valid ⟨(s.regs.rsp + 1040#64),24⟩) :
    WriteFrame l f text (byteView s.mem) (byteView (cipherListState base s).mem) ⟨(s.regs.rsp + 1040#64),24⟩ := by
  have words := init_frame (l := l) (f := f) (text := text) s.mem (s.regs.rsp + 1040#64) 1304 0 fit
  simp only [cipherListState,cipherList3,cipherList2,cipherList1,BitVec.add_zero]
  exact words

end Discv5.PacketEncode.X86_64
