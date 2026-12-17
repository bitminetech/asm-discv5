import ImportedProofs.Discv5NodesSend.RISCV64Start

noncomputable section

namespace Discv5.NodesSend.RISCV64
open SendMessage (Layout Input Word)
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}

theorem bytes_view (p : Placement) (s : Machine) (q : Address) (n : Nat) :
    RLPBytes.RISCV64.readBytes (ReqidOut.RISCV64.layout p) s q n =
      Copy.ARM64.readBytes (ramView p s) q n := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    rw [RLPBytes.RISCV64.readBytes,Copy.ARM64.readBytes,ih]
    rfl

structure Args (p : Placement) (l : Layout) (r : Request) (s : Machine) : Prop where
  arch : l.isa = .riscv64
  sp : (stackPointer s) = level l
  work : ReqidOut.RISCV64.scratch s = l.scratch.base
  parsed : Parsed (ramView p s) l r

namespace Args
variable (h : Args p l r s) (g : Space l i r code)
include h

theorem dst : ReqidOut.RISCV64.destination s = (Reply.payload l).base := by
  rw [ReqidOut.RISCV64.destination,h.work]
  rfl

theorem size : (ReqidOut.RISCV64.length p s).toNat = r.id.length := by
  rw [ReqidOut.RISCV64.length,ReqidOut.RISCV64.lengthAddress,h.work,← view_word]
  exact h.parsed.size

theorem bytes : ReqidOut.RISCV64.identifier p s = r.id := by
  rw [ReqidOut.RISCV64.identifier,h.size,ReqidOut.RISCV64.source,h.work,bytes_view]
  exact h.parsed.bytes

theorem encoded : ReqidOut.RISCV64.encoded p s = ReqidOut.reference r.id := by
  rw [ReqidOut.RISCV64.encoded,h.bytes]

theorem write {q} (hit : (ReqidOut.RISCV64.output p s).Contains q) :
    (Reply.fields l (response r)).Contains q := by
  rw [ReqidOut.RISCV64.output,h.dst,h.encoded] at hit
  unfold Reply.fields
  rw [payload_size,Request.idBytes]
  refine ⟨hit.1,?_⟩
  have hi := hit.2
  change q.toNat < (Reply.payload l).base.toNat + (ReqidOut.reference r.id).length at hi
  change q.toNat < (Reply.payload l).base.toNat +
    ((ReqidOut.reference r.id).length + r.totalBytes.length + r.header.length + r.body.length)
  omega

include g
theorem scratch_in {q} (hit : (ReqidOut.RISCV64.input p s).Contains q) : l.scratch.Contains q := by
  rw [ReqidOut.RISCV64.input,ReqidOut.RISCV64.source,h.work,h.size] at hit
  have src : SendMessage.Within (Layout.atOffset l.scratch 64 8) l.scratch :=
    SendMessage.offset_within g.inner.valid.scratch.1 (by have := g.inner.valid.room; omega) (by decide)
  exact src.2 _ ⟨hit.1,Nat.lt_of_lt_of_le hit.2 (Nat.add_le_add_left g.valid.idSize _)⟩

theorem metadata {q} (hit : (ReqidOut.RISCV64.lengthLoan s).Contains q) : l.scratch.Contains q := by
  rw [ReqidOut.RISCV64.lengthLoan,ReqidOut.RISCV64.lengthAddress,h.work] at hit
  have loc : SendMessage.Within (Layout.atOffset l.scratch 72 8) l.scratch :=
    SendMessage.offset_within g.inner.valid.scratch.1 (by have := g.inner.valid.room; omega) (by decide)
  exact loc.2 _ hit

theorem scratch_out {q} (hit : (ReqidOut.RISCV64.output p s).Contains q) : l.scratch.Contains q :=
  g.inner.source.2 _ (h.write hit)

theorem capacity : (ReqidOut.RISCV64.scratch s).toNat + ReqidOut.destinationOffset +
    (ReqidOut.RISCV64.encoded p s).length < 2^64 := by
  have fit := g.inner.input_end
  rw [payload_size,Request.idBytes] at fit
  rw [h.work,h.encoded]
  unfold MsgFinish.payloadOffset at fit
  unfold ReqidOut.destinationOffset
  omega

theorem stack_in {q} (hit : (ReqidOut.RISCV64.stack s).Contains q) : nested l q := by
  change (⟨(stackPointer s) - 112#64,112⟩ : Region).Contains q at hit
  have width : (Reply.upper l).bytes = 112 := by rw [Reply.upper,h.arch]
  have link : l.linkBytes = 0 := by rw [Layout.linkBytes,h.arch]; rfl
  rw [h.sp,level,width,show BitVec.ofNat 64 112 = 112#64 from rfl,BitVec.add_sub_cancel] at hit
  have lo := g.inner.upper_base
  change l.sp.toNat ≤ q.toNat ∧ q.toNat < l.sp.toNat + 112 at hit
  unfold nested Crypto.Baseline.Region.Contains
  omega

theorem aligned : (stackPointer s).toNat % 16 = 0 := by
  have width : (Reply.upper l).bytes = 112 := by rw [Reply.upper,h.arch]
  have pre := g.inner.valid.stackAlign
  have link : l.linkBytes = 0 := by rw [Layout.linkBytes,h.arch]; rfl
  rw [h.sp,g.level_nat,width]
  omega

theorem lower : 112 ≤ (stackPointer s).toNat := by
  rw [h.sp,g.level_nat,Reply.upper,h.arch]
  exact Nat.le_add_left _ _

end Args
end Discv5.NodesSend.RISCV64
