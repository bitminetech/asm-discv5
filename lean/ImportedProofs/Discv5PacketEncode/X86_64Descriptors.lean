import ImportedProofs.Discv5PacketEncode.X86_64Views

namespace Discv5.PacketEncode.X86_64

open Crypto.Baseline (Address)
open X86
open Crypto.X86_64 (byteView byteView_read64)

set_option maxRecDepth 33000
set_option maxHeartbeats 2300000

theorem aadList_descriptor (base : Address) (s : Cpu) :
    Descriptor (byteView (aadListState base s).mem)
      (s.regs.rbx + 528#64) 536 (s.mem.readSize .q (s.regs.rsp + 2344#64)).toNat := by
  have words := init_words s.mem (s.regs.rbx + 528#64) 536 (s.mem.readSize .q (s.regs.rsp + 2344#64)).toNat
  rw [BitVec.ofNat_toNat] at words
  simp only [BitVec.add_assoc] at words
  exact words

theorem plainList_descriptor (base : Address) (s : Cpu) :
    Descriptor (byteView (plainListState base s).mem)
      (s.regs.rsp) 520 (s.regs.rax - 16#64).toNat := by
  have words := init_words s.mem (s.regs.rsp) 520 (s.regs.rax - 16#64).toNat
  rw [BitVec.ofNat_toNat] at words
  simp only [plainListState,plainList4,plainList3,plainList2,plainList1,BitVec.add_zero]
  exact words

theorem maskList_descriptor (base : Address) (s : Cpu) :
    Descriptor (byteView (maskListState base s).mem)
      (s.regs.rsp + 520#64) 520 0 := by
  have words := init_words s.mem (s.regs.rsp + 520#64) 520 0
  simp only [BitVec.add_assoc] at words
  exact words

theorem wireList_descriptor (base : Address) (s : Cpu) (cap : Nat)
    (size : (byteView s.mem).read64 (s.regs.r14) = BitVec.ofNat 64 cap) :
    Descriptor (byteView (wireListState base s).mem)
      (s.regs.r14) cap ((s.mem.writeSize .q (s.regs.r14 + 8#64) 24#64).readSize .q (s.regs.rsp + 2352#64)).toNat := by
  have words := publish_words s.mem (s.regs.r14) cap ((s.mem.writeSize .q (s.regs.r14 + 8#64) 24#64).readSize .q (s.regs.rsp + 2352#64)).toNat size
  rw [BitVec.ofNat_toNat] at words
  exact words

theorem cipherList_descriptor (base : Address) (s : Cpu) :
    Descriptor (byteView (cipherListState base s).mem)
      (s.regs.rsp + 1040#64) 1304 0 := by
  have words := init_words s.mem (s.regs.rsp + 1040#64) 1304 0
  simp only [cipherListState,cipherList3,cipherList2,cipherList1,BitVec.add_zero]
  exact words

end Discv5.PacketEncode.X86_64
