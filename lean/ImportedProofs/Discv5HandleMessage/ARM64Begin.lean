import ImportedProofs.Discv5HandleMessage.ARM64Tag

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 6000000

open SendMessage (Layout Word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : State}

def beginState (base : Address) (n offset : Nat) (tag : UInt8) (s : State) :=
  tagState base offset tag (headState base n s)

theorem begin_run (entry : SaveEntry initial) (cur : Cursor initial 7 s)
    (arg : s.readReg64 (.gpr 0) = l.scratch.base)
    (h : Incoming l s.mem plaintext offset)
    (grant : s.mem.canRead (l.plaintext.base + 16#64) 8 = true)
    (size : 0 < body.size)
    (split : plaintext.data.toList = tag :: body.data.toList)
    (read : s.mem.canRead (l.plaintext.base + 8#64) 8 = true)
    (byte : s.mem.canRead (inputStart l offset) 1 = true) :
    Replay initial.pc (continuation initial) s
      (headTrace initial.pc l ++ tagTrace initial.pc l offset) (beginState initial.pc plaintext.size offset tag s) ∧
    Cursor initial 19 (beginState initial.pc plaintext.size offset tag s) := by
  have large : ¬ plaintext.size < 2 := by have := (h.unpack split).2.2; omega
  obtain ⟨a,t⟩ := head_run entry cur arg h grant
  rw [if_neg large] at t
  have ptr : s.readReg64 (.gpr 0) + 5472 = l.plaintext.base := by rw [arg]; rfl
  obtain ⟨b,u⟩ := tag_run entry t ptr h split read byte
  exact ⟨a.append b,u⟩

theorem begin_args (base : Address) (n offset : Nat) (tag : UInt8) (s : State) :
    let t := beginState base (n+1) offset tag s
    t.readReg64 (.gpr 21) = s.readReg64 (.gpr 0) + 9384 ∧
    t.readReg64 (.gpr 9) = BitVec.ofNat 64 n ∧
    t.readReg64 (.gpr 22) = tag.toBitVec.zeroExtend 64 ∧ t.mem = s.mem := by
  refine ⟨rfl,?_,rfl,rfl⟩
  change BitVec.ofNat 64 (n + 1) - 1#64 = _
  rw [BitVec.ofNat_add,BitVec.add_sub_cancel]

end Discv5.HandleMessage.ARM64
