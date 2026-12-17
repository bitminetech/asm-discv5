import ImportedProofs.Discv5RequestDispatch.X86_64Sent
import ImportedProofs.Discv5RequestDispatch.Buffer

namespace Discv5.RequestDispatch.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open Reply (CallFrame)
open Discv5.Bucket.X86_64 (writeN_outside)

set_option maxRecDepth 28000
set_option maxHeartbeats 2200000

variable {s t : Cpu} {l : Layout} {i : Input} {q : Word}
variable {auth : MsgFinish.X86_64.Authority}

variable {code : Address → Prop}


theorem call_frame (g : Space l i code) (arch : l.isa = .x86_64)
    (m : Mem) (addr value : Address) (eq : addr = l.sp) :
    CallFrame l code (byteView m) (byteView (m.writeSize .q addr value)) := by
  intro q _ free
  apply writeN_outside _ _ _ _ 8
  intro j hj hit
  apply free
  rw [hit,eq]
  have pos : (l.sp+BitVec.ofNat 64 j).toNat = l.sp.toNat+j := by
    have top := g.valid.stackTop
    have link : l.linkBytes = 8 := by rw [Layout.linkBytes,arch]; rfl
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  have low : l.stack.base.toNat = l.sp.toNat - l.depth :=
    Layout.stack_start g.valid (Nat.le_refl _)
  have bytes : l.stack.bytes = l.depth+8 := by
    change l.depth + l.linkBytes = _
    rw [Layout.linkBytes,arch]
    rfl
  have room := g.valid.stackRoom
  unfold Crypto.Baseline.Region.Contains
  omega

end Discv5.RequestDispatch.X86_64
