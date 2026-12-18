import ImportedProofs.Discv5HandleMessage.ScratchWords
import ImportedProofs.Discv5HandleMessage.X86_64Select

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 420000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : Cpu}

variable {d : SendMessage.Input} {base : Address}

theorem hold_word (v : l.Valid d) (t : Mem) (q w : Address)
    (slot : WordSlot l q) :
    Retained l (byteView t) (byteView (t.writeSize .q q w)) := by
  apply retained_of_bytes v
  intro z hit
  apply Bucket.X86_64.writeN_outside t q z w 8
  rintro k hk rfl
  exact slot.apart k hk hit

theorem fill_hold (v : l.Valid d) (s : Cpu) :
    Retained l (byteView s.mem) (byteView (fillState base (encodedArea l).base s).mem) := by
  let q := (encodedArea l).base
  let t := s.mem.writeSize .q (q+16#64) s.regs.rax
  let u := t.writeSize .q q 1304
  have length := hold_word v s.mem _ s.regs.rax (encoded_slot v (k := 16) (by decide))
  have capacity := hold_word v t _ 1304 (encoded_base v)
  have offset := hold_word v u _ 24 (encoded_slot v (k := 8) (by decide))
  rw [(fill_args base q s).2.2.2]
  exact (length.trans capacity).trans offset

theorem blank_hold (v : l.Valid d) (s : Cpu) :
    Retained l (byteView s.mem) (byteView (blankState base l.scratch.base s).mem) := by
  let t := s.mem.writeSize .q (l.scratch.base+72#64) s.regs.rbp
  have count := hold_word v s.mem _ s.regs.rbp (id_count v)
  have blank := hold_word v t _ 0 (id_base v)
  rw [blank_memory]
  exact count.trans blank

theorem enter_hold (v : l.Valid d) (work : s.regs.r15 = l.scratch.base)
    (ptr : s.regs.r12 = (encodedArea l).base) :
    Retained l (byteView s.mem) (byteView (enterState base l s).mem) := by
  rw [(enter_args base l s work ptr).2.2]
  exact hold_word v s.mem _ 40984 (items_slot v)

end Discv5.HandleMessage.X86_64
