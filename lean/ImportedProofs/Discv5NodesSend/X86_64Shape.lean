import ImportedProofs.Discv5NodesSend.X86_64Start

namespace Discv5.NodesSend.X86_64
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

theorem return_in (g : Space l i r code) (arch : l.isa = .x86_64) {q : Address}
    (hit : (⟨level l,8⟩ : Region).Contains q) : (Reply.upper l).Contains q := by
  have lo := g.inner.upper_base
  have start := g.level_nat
  have width : (Reply.upper l).bytes = 64 := by rw [Reply.upper,arch]
  have link : l.linkBytes = 8 := by rw [Layout.linkBytes,arch]; rfl
  change (level l).toNat ≤ q.toNat ∧ q.toNat < (level l).toNat + 8 at hit
  unfold Crypto.Baseline.Region.Contains
  omega

structure Args (l : Layout) (r : Request) (s : Cpu) : Prop where
  arch : l.isa = .x86_64
  sp : s.regs.rsp = level l
  work : ReqidOut.X86_64.scratch s = l.scratch.base
  parsed : Parsed (byteView s.mem) l r

namespace Args
variable (h : Args l r s) (g : Space l i r code)
include h

theorem dst : ReqidOut.X86_64.destination s = (Reply.payload l).base := by
  rw [ReqidOut.X86_64.destination,h.work]
  rfl

theorem size : (ReqidOut.X86_64.length s).toNat = r.id.length := by
  rw [ReqidOut.X86_64.length,ReqidOut.X86_64.lengthAddress,h.work,byteView_read64]
  exact h.parsed.size

theorem bytes : ReqidOut.X86_64.identifier s = r.id := by
  rw [ReqidOut.X86_64.identifier,h.size,ReqidOut.X86_64.source,h.work,RLPBytes.X86_64.readBytes,Reply.X86_64.bytes_view]
  exact h.parsed.bytes

theorem encoded : ReqidOut.X86_64.encoded s = ReqidOut.reference r.id := by
  rw [ReqidOut.X86_64.encoded,h.bytes]

theorem write {q} (hit : (ReqidOut.X86_64.output s).Contains q) :
    (Reply.fields l (response r)).Contains q := by
  rw [ReqidOut.X86_64.output,h.dst,h.encoded] at hit
  unfold Reply.fields
  rw [payload_size,Request.idBytes]
  refine ⟨hit.1,?_⟩
  have hi := hit.2
  change q.toNat < (Reply.payload l).base.toNat + (ReqidOut.reference r.id).length at hi
  change q.toNat < (Reply.payload l).base.toNat +
    ((ReqidOut.reference r.id).length + r.totalBytes.length + r.header.length + r.body.length)
  omega

include g
theorem scratch_in {q} (hit : (ReqidOut.X86_64.input s).Contains q) : l.scratch.Contains q := by
  rw [ReqidOut.X86_64.input,ReqidOut.X86_64.source,h.work,h.size] at hit
  have src : SendMessage.Within (Layout.atOffset l.scratch 64 8) l.scratch :=
    SendMessage.offset_within g.inner.valid.scratch.1 (by have := g.inner.valid.room; omega) (by decide)
  exact src.2 _ ⟨hit.1,Nat.lt_of_lt_of_le hit.2 (Nat.add_le_add_left g.valid.idSize _)⟩

theorem metadata {q} (hit : (ReqidOut.X86_64.lengthLoan s).Contains q) : l.scratch.Contains q := by
  rw [ReqidOut.X86_64.lengthLoan,ReqidOut.X86_64.lengthAddress,h.work] at hit
  have loc : SendMessage.Within (Layout.atOffset l.scratch 72 8) l.scratch :=
    SendMessage.offset_within g.inner.valid.scratch.1 (by have := g.inner.valid.room; omega) (by decide)
  exact loc.2 _ hit

theorem scratch_out {q} (hit : (ReqidOut.X86_64.output s).Contains q) : l.scratch.Contains q :=
  g.inner.source.2 _ (h.write hit)

theorem capacity : (ReqidOut.X86_64.scratch s).toNat + ReqidOut.destinationOffset +
    (ReqidOut.X86_64.encoded s).length < 2^64 := by
  have fit := g.inner.input_end
  rw [payload_size,Request.idBytes] at fit
  rw [h.work,h.encoded]
  unfold MsgFinish.payloadOffset at fit
  unfold ReqidOut.destinationOffset
  omega

theorem stack_in {q} (hit : (ReqidOut.X86_64.stack s).Contains q) : nested l q := by
  change (⟨s.regs.rsp - 64#64,64⟩ : Region).Contains q at hit
  have width : (Reply.upper l).bytes = 64 := by rw [Reply.upper,h.arch]
  have link : l.linkBytes = 8 := by rw [Layout.linkBytes,h.arch]; rfl
  rw [h.sp,level,width,show BitVec.ofNat 64 64 = 64#64 from rfl,BitVec.add_sub_cancel] at hit
  have lo := g.inner.upper_base
  change l.sp.toNat ≤ q.toNat ∧ q.toNat < l.sp.toNat + 64 at hit
  have bottom : l.stack.base.toNat = l.sp.toNat - l.depth :=
    Layout.stack_start g.inner.valid (Nat.le_refl _)
  have room := g.inner.valid.stackRoom
  have count : l.stack.bytes = l.depth + l.linkBytes := rfl
  unfold nested Crypto.Baseline.Region.Contains
  omega

theorem aligned : s.regs.rsp.toNat % 16 = 8 := by
  have width : (Reply.upper l).bytes = 64 := by rw [Reply.upper,h.arch]
  have pre := g.inner.valid.stackAlign
  have link : l.linkBytes = 8 := by rw [Layout.linkBytes,h.arch]; rfl
  rw [h.sp,g.level_nat,width]
  omega

theorem lower : 64 ≤ s.regs.rsp.toNat := by
  rw [h.sp,g.level_nat,Reply.upper,h.arch]
  exact Nat.le_add_left _ _

end Args
end Discv5.NodesSend.X86_64
