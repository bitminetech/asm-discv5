import ImportedProofs.Discv5HandleMessage.ScratchWords
import ImportedProofs.Discv5HandleMessage.ARM64Select

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 420000

open SendMessage (Layout Word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : State}

variable {d : SendMessage.Input} {base : Address}

theorem hold_word (v : l.Valid d) (t : Memory) (q w : Address)
    (slot : WordSlot l q) :
    Retained l t (t.write64 q w) := by
  apply retained_of_bytes v
  intro z hit
  have miss : ¬ Zero.ARM64.Within q 8 z := by
    rintro ⟨k,hk,rfl⟩
    exact slot.apart k hk hit
  unfold Memory.read8
  rw [Bucket.ARM64.write64_outside t q z w miss]

theorem fill_hold (v : l.Valid d) (len : Address) :
    Retained l s.mem (fillState base (encodedArea l).base len s).mem := by
  let q := (encodedArea l).base
  let t := s.mem.write64 (q+16#64) len
  let u := t.write64 q 1304
  have length := hold_word v s.mem _ len (encoded_slot v (k := 16) (by decide))
  have capacity := hold_word v t _ 1304 (encoded_base v)
  have offset := hold_word v u _ 24 (encoded_slot v (k := 8) (by decide))
  rw [(fill_args base q len s).2.2.2]
  exact (length.trans capacity).trans offset

theorem blank_hold (v : l.Valid d) (len : Address) :
    Retained l s.mem (blankState base l.scratch.base len s).mem := by
  let t := s.mem.write64 (l.scratch.base+72#64) len
  have count := hold_word v s.mem _ len (id_count v)
  have blank := hold_word v t _ 0 (id_base v)
  rw [blank_memory]
  exact count.trans blank

theorem enter_hold (v : l.Valid d) (work : s.readReg64 (.gpr 28) = l.scratch.base)
    (ptr : s.readReg64 (.gpr 21) = (encodedArea l).base) :
    Retained l s.mem (enterState base l s).mem := by
  rw [(enter_args base l s work ptr).2.2]
  exact hold_word v s.mem _ 40984 (items_slot v)

end Discv5.HandleMessage.ARM64
