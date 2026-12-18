import ImportedProofs.Discv5HandleMessage.BufferPath
import ImportedProofs.Discv5HandleMessage.X86_64Transfer

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 600000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : Cpu}

open PacketEncode (SameBytes)
variable {m : Arm64.Memory} {n : Nat}

theorem put_word (l : Layout) (s : Mem) (q w : Word) :
    Put l q w (byteView s) (byteView (s.writeSize .q q w)) := by
  constructor
  · rw [← byteView_read64]
    exact Bucket.X86_64.read_write_word _ _ _
  · intro z _ miss
    apply Bucket.X86_64.writeN_outside s q z w 8
    exact fun j hj eq => miss ⟨j,hj,eq⟩

theorem fill_agrees (base : Address)
    (prior : SameBytes m (byteView s.mem) l.scratch) (value : s.regs.rax = (BitVec.ofNat 64 n)) :
    SameBytes (stage l m n) (byteView (fillState base (encodedArea l).base s).mem) l.scratch := by
  rw [(fill_args base (encodedArea l).base s).2.2.2,value]
  let q := (encodedArea l).base
  have a := (put_word l s.mem (q+16#64) (BitVec.ofNat 64 n)).agrees prior
  have b := (put_word l (s.mem.writeSize .q (q+16#64) (BitVec.ofNat 64 n)) q 1304).agrees a
  have c := (put_word l _ (q+8#64) 24).agrees b
  exact c

theorem blank_agrees (base : Address) (prior : SameBytes m (byteView s.mem) l.scratch)
    (value : s.regs.rbp = (BitVec.ofNat 64 n)) :
    SameBytes (clear l m n) (byteView (blankState base l.scratch.base s).mem) l.scratch := by
  rw [blank_memory,value]
  have a := (put_word l s.mem (l.scratch.base+72#64) (BitVec.ofNat 64 n)).agrees prior
  have b := (put_word l _ (l.scratch.base+64#64) 0).agrees a
  exact b

theorem enter_agrees (base : Address) (prior : SameBytes (copied l m body) (byteView s.mem) l.scratch)
    (work : s.regs.r15 = l.scratch.base) (ptr : s.regs.r12 = (encodedArea l).base) :
    SameBytes (staged l m body) (byteView (enterState base l s).mem) l.scratch := by
  rw [(enter_args base l s work ptr).2.2]
  exact (put_word l s.mem (OnPong.itemsArea l).base 40984).agrees prior

end Discv5.HandleMessage.X86_64
