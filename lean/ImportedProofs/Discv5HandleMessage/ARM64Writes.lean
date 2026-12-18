import ImportedProofs.Discv5HandleMessage.BufferPath
import ImportedProofs.Discv5HandleMessage.ARM64Transfer

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 600000

open SendMessage (Layout Word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : State}

open PacketEncode (SameBytes)
variable {m : Arm64.Memory} {n : Nat}

theorem put_word (l : Layout) (s : Arm64.Memory) (q w : Word) :
    Put l q w s (s.write64 q w) := by
  refine ⟨Bucket.ARM64.read64_write64 _ _ _,?_⟩
  intro z _ miss
  unfold Memory.read8
  rw [Bucket.ARM64.write64_outside s q z w miss]

theorem fill_agrees (base : Address)
    (prior : SameBytes m s.mem l.scratch) :
    SameBytes (stage l m n) (fillState base (encodedArea l).base (BitVec.ofNat 64 n) s).mem l.scratch := by
  rw [(fill_args base (encodedArea l).base (BitVec.ofNat 64 n) s).2.2.2]
  let q := (encodedArea l).base
  have a := (put_word l s.mem (q+16#64) (BitVec.ofNat 64 n)).agrees prior
  have b := (put_word l (s.mem.write64 (q+16#64) (BitVec.ofNat 64 n)) q 1304).agrees a
  have c := (put_word l _ (q+8#64) 24).agrees b
  exact c

theorem blank_agrees (base : Address) (prior : SameBytes m s.mem l.scratch) :
    SameBytes (clear l m n) (blankState base l.scratch.base (BitVec.ofNat 64 n) s).mem l.scratch := by
  rw [blank_memory]
  have a := (put_word l s.mem (l.scratch.base+72#64) (BitVec.ofNat 64 n)).agrees prior
  have b := (put_word l _ (l.scratch.base+64#64) 0).agrees a
  exact b

theorem enter_agrees (base : Address) (prior : SameBytes (copied l m body) s.mem l.scratch)
    (work : s.readReg64 (.gpr 28) = l.scratch.base)
    (ptr : s.readReg64 (.gpr 21) = (encodedArea l).base) :
    SameBytes (staged l m body) (enterState base l s).mem l.scratch := by
  rw [(enter_args base l s work ptr).2.2]
  exact (put_word l s.mem (OnPong.itemsArea l).base 40984).agrees prior

end Discv5.HandleMessage.ARM64
