import ImportedProofs.Discv5Reply.X86_64Start

namespace Discv5.Reply.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}

open Discv5.Bucket.X86_64 (writeN_outside read_write_word)

theorem call_frame (g : Space l i r code) (arch : l.isa = .x86_64)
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

namespace Start
variable (o : Start l i r code initial)
include o

theorem args : Args l r (first initial) := by
  refine ⟨o.arch,(congrArg (fun z => z-8#64) (setup_cursor initial).2.1).trans o.sp,o.work,o.kind,?_⟩
  change initial.regs.rdx - (initial.regs.rdi + 11016#64) = _
  rw [o.last,o.work]
  rw [BitVec.add_comm (payload l).base]
  exact BitVec.add_sub_cancel _ (payload l).base

theorem called_frame : CallFrame l code (byteView (frameState initial).mem) (byteView (first initial).mem) :=
  call_frame o.space o.arch (frameState initial).mem ((frameState initial).regs.rsp-8)
    (sitePC initial.rip 9) ((congrArg (fun z => z-8#64) (setup_cursor initial).2.1).trans o.sp)

theorem enter (m : MsgFinish.X86_64.ReplyMapping auth (first initial) code) :
    MsgFinish.X86_64.Entry auth (first initial) := by
  exact finish_entry o.args o.space m o.entry.running o.direction

end Start
end Discv5.Reply.X86_64
