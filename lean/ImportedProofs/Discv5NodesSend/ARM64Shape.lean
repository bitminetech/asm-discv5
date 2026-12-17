import ImportedProofs.Discv5NodesSend.ARM64Start

namespace Discv5.NodesSend.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : State}

structure Args (l : Layout) (r : Request) (s : State) : Prop where
  arch : l.isa = .arm64
  sp : s.sp = level l
  work : ReqidOut.ARM64.scratch s = l.scratch.base
  parsed : Parsed s.mem l r

namespace Args
variable (h : Args l r s) (g : Space l i r code)
include h

theorem dst : ReqidOut.ARM64.destination s = (Reply.payload l).base := by
  rw [ReqidOut.ARM64.destination,h.work]
  rfl

theorem size : (ReqidOut.ARM64.length s).toNat = r.id.length := by
  rw [ReqidOut.ARM64.length,ReqidOut.ARM64.lengthAddress,h.work]
  exact h.parsed.size

theorem bytes : ReqidOut.ARM64.identifier s = r.id := by
  rw [ReqidOut.ARM64.identifier,h.size,ReqidOut.ARM64.source,h.work]
  exact h.parsed.bytes

theorem encoded : ReqidOut.ARM64.encoded s = ReqidOut.reference r.id := by
  rw [ReqidOut.ARM64.encoded,h.bytes]

theorem write {q} (hit : (ReqidOut.ARM64.output s).Contains q) :
    (Reply.fields l (response r)).Contains q := by
  rw [ReqidOut.ARM64.output,h.dst,h.encoded] at hit
  unfold Reply.fields
  rw [payload_size,Request.idBytes]
  refine ⟨hit.1,?_⟩
  have hi := hit.2
  change q.toNat < (Reply.payload l).base.toNat + (ReqidOut.reference r.id).length at hi
  change q.toNat < (Reply.payload l).base.toNat +
    ((ReqidOut.reference r.id).length + r.totalBytes.length + r.header.length + r.body.length)
  omega

include g
theorem scratch_in {q} (hit : (ReqidOut.ARM64.input s).Contains q) : l.scratch.Contains q := by
  rw [ReqidOut.ARM64.input,ReqidOut.ARM64.source,h.work,h.size] at hit
  have src : SendMessage.Within (Layout.atOffset l.scratch 64 8) l.scratch :=
    SendMessage.offset_within g.inner.valid.scratch.1 (by have := g.inner.valid.room; omega) (by decide)
  exact src.2 _ ⟨hit.1,Nat.lt_of_lt_of_le hit.2 (Nat.add_le_add_left g.valid.idSize _)⟩

theorem metadata {q} (hit : (ReqidOut.ARM64.lengthLoan s).Contains q) : l.scratch.Contains q := by
  rw [ReqidOut.ARM64.lengthLoan,ReqidOut.ARM64.lengthAddress,h.work] at hit
  have loc : SendMessage.Within (Layout.atOffset l.scratch 72 8) l.scratch :=
    SendMessage.offset_within g.inner.valid.scratch.1 (by have := g.inner.valid.room; omega) (by decide)
  exact loc.2 _ hit

theorem scratch_out {q} (hit : (ReqidOut.ARM64.output s).Contains q) : l.scratch.Contains q :=
  g.inner.source.2 _ (h.write hit)

theorem capacity : (ReqidOut.ARM64.scratch s).toNat + ReqidOut.destinationOffset +
    (ReqidOut.ARM64.encoded s).length < 2^64 := by
  have fit := g.inner.input_end
  rw [payload_size,Request.idBytes] at fit
  rw [h.work,h.encoded]
  unfold MsgFinish.payloadOffset at fit
  unfold ReqidOut.destinationOffset
  omega

theorem stack_in {q} (hit : (ReqidOut.ARM64.stack s).Contains q) : nested l q := by
  change (⟨s.sp - 96#64,96⟩ : Region).Contains q at hit
  have width : (Reply.upper l).bytes = 96 := by rw [Reply.upper,h.arch]
  have link : l.linkBytes = 0 := by rw [Layout.linkBytes,h.arch]; rfl
  rw [h.sp,level,width,show BitVec.ofNat 64 96 = 96#64 from rfl,BitVec.add_sub_cancel] at hit
  have lo := g.inner.upper_base
  change l.sp.toNat ≤ q.toNat ∧ q.toNat < l.sp.toNat + 96 at hit
  unfold nested Crypto.Baseline.Region.Contains
  omega

theorem aligned : s.sp.toNat % 16 = 0 := by
  have width : (Reply.upper l).bytes = 96 := by rw [Reply.upper,h.arch]
  have pre := g.inner.valid.stackAlign
  have link : l.linkBytes = 0 := by rw [Layout.linkBytes,h.arch]; rfl
  rw [h.sp,g.level_nat,width]
  omega

theorem lower : 96 ≤ s.sp.toNat := by
  rw [h.sp,g.level_nat,Reply.upper,h.arch]
  exact Nat.le_add_left _ _

end Args
end Discv5.NodesSend.ARM64
