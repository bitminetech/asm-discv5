import ImportedProofs.Discv5HandleMessage.Shield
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

variable {code : Address → Prop} {d : SendMessage.Input} {base : Address}

theorem protect_word (free : ∀ z, code z → ¬l.scratch.Contains z) (t : Mem) (q w : Address)
    (slot : WordSlot l q) :
    Shield code (byteView t) (byteView (t.writeSize .q q w)) := by
  constructor
  intro z hit
  apply Bucket.X86_64.writeN_outside t q z w 8
  rintro k hk rfl
  exact free _ hit (slot.inside.2 _ (Crypto.ARM64.Imported.caller_region_contains_offset _ slot.inside.1 k hk))

theorem fill_shield (v : l.Valid d) (free : ∀ z, code z → ¬l.scratch.Contains z) (s : Cpu) :
    Shield code (byteView s.mem) (byteView (fillState base (encodedArea l).base s).mem) := by
  let q := (encodedArea l).base
  let t := s.mem.writeSize .q (q+16#64) s.regs.rax
  let u := t.writeSize .q q 1304
  have length := protect_word free s.mem _ s.regs.rax (encoded_slot v (k := 16) (by decide))
  have capacity := protect_word free t _ 1304 (encoded_base v)
  have offset := protect_word free u _ 24 (encoded_slot v (k := 8) (by decide))
  rw [(fill_args base q s).2.2.2]
  exact (length.trans capacity).trans offset

theorem blank_shield (v : l.Valid d) (free : ∀ z, code z → ¬l.scratch.Contains z) (s : Cpu) :
    Shield code (byteView s.mem) (byteView (blankState base l.scratch.base s).mem) := by
  let t := s.mem.writeSize .q (l.scratch.base+72#64) s.regs.rbp
  have count := protect_word free s.mem _ s.regs.rbp (id_count v)
  have blank := protect_word free t _ 0 (id_base v)
  rw [blank_memory]
  exact count.trans blank

theorem enter_shield (v : l.Valid d) (free : ∀ z, code z → ¬l.scratch.Contains z) (work : s.regs.r15 = l.scratch.base)
    (ptr : s.regs.r12 = (encodedArea l).base) :
    Shield code (byteView s.mem) (byteView (enterState base l s).mem) := by
  rw [(enter_args base l s work ptr).2.2]
  exact protect_word free s.mem _ 40984 (items_slot v)

theorem link_shield (n : Mem) (addr back : Address)
    (free : ∀ k < 8, ¬code (addr+BitVec.ofNat 64 k)) :
    Shield code (byteView n) (byteView (n.writeSize .q addr back)) := by
  constructor
  intro q h
  apply Bucket.X86_64.writeN_outside n addr q back 8
  rintro k hk rfl
  exact free k hk h

end Discv5.HandleMessage.X86_64
