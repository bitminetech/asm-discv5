import ImportedProofs.Discv5HandleMessage.ARM64Transfers

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 6000000

open SendMessage (Layout Word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : State}


open OnPong.ARM64 (Returned)
variable {base : Address} {n : Nat} {t : State}

structure Tagged (l : Layout) (tag : UInt8) (s : State) : Prop where
  work : s.readReg64 (.gpr 28) = l.scratch.base
  label : s.readReg64 (.gpr 22) = tag.toBitVec.zeroExtend 64

structure BodyArgs (l : Layout) (tag : UInt8) (n offset : Nat) (s : State) : Prop extends Tagged l tag s where
  out : s.readReg64 (.gpr 21) = (encodedArea l).base
  src : s.readReg64 (.gpr 19) = inputStart l offset
  count : s.readReg64 (.gpr 20) = BitVec.ofNat 64 (n+1)
  len : s.readReg64 (.gpr 9) = BitVec.ofNat 64 n

theorem begin_body (base : Address) (n offset : Nat) (tag : UInt8)
    (arg : s.readReg64 (.gpr 0) = l.scratch.base) :
    BodyArgs l tag n offset (beginState base (n+1) offset tag s) := by
  obtain ⟨dst,len,kind,_⟩ := begin_args base n offset tag s
  rw [arg] at dst
  refine ⟨⟨arg,kind⟩,dst,?_,rfl,len⟩
  change s.readReg64 (.gpr 0) + 5472 + BitVec.ofNat 64 offset = _
  rw [arg]; rfl

theorem fill_keeps (base : Address) (h : BodyArgs l tag n offset s) :
    let t := fillState base (encodedArea l).base (BitVec.ofNat 64 n) s
    Tagged l tag t ∧ t.readReg64 (.gpr 21) = (encodedArea l).base ∧ t.sp = s.sp := by
  exact ⟨⟨h.work,h.label⟩,h.out,rfl⟩

theorem body_back (ret : Returned (moveCall base 28 s) t)
    (h : Tagged l tag s) (out : s.readReg64 (.gpr 21) = (encodedArea l).base) :
    Tagged l tag t ∧ t.readReg64 (.gpr 21) = (encodedArea l).base ∧ t.sp = s.sp := by
  obtain ⟨_,sp,_,saved⟩ := move_back ret
  have work := saved 28 (by decide) (by decide)
  have label := saved 22 (by decide) (by decide)
  have ptr := saved 21 (by decide) (by decide)
  exact ⟨⟨work.trans h.work,label.trans h.label⟩,ptr.trans out,sp⟩

end Discv5.HandleMessage.ARM64
