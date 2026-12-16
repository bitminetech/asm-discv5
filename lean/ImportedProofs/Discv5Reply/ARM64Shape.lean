import ImportedProofs.Discv5Reply.Space
import Proofs.Discv5ReplyARM64Calls
import Equal.Discv5MsgFinishARM64
import Equal.Discv5SendMessageARM64

namespace Discv5.Reply.ARM64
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

structure Links : Prop where
  finish : Equal MsgFinish.ARM64.requirements
  send : Equal SendMessage.ARM64.requirements
  targets : ∀ k : Site, linkedCall k = true

theorem links : Links :=
  ⟨ARM64.discv5_msg_finish.equal,ARM64.discv5_send_message.equal,
    every_call_linked⟩

structure Args (l : Layout) (r : Request) (s : State) : Prop where
  arch : l.isa = .arm64
  sp : s.sp = l.sp
  work : MsgFinish.ARM64.scratch s = l.scratch.base
  kind : MsgFinish.ARM64.kind s = r.kind
  length : MsgFinish.ARM64.length s = BitVec.ofNat 64 r.payload.length

namespace Args
variable (h : Args l r s) (g : Space l i r code)
include h

theorem src : MsgFinish.ARM64.source s = (payload l).base := by
  rw [MsgFinish.ARM64.source,h.work]
  rfl

theorem dst : MsgFinish.ARM64.destination s = l.plaintext.base := by
  rw [MsgFinish.ARM64.destination,h.work]
  rfl

include g

theorem read (q : Address) : (MsgFinish.ARM64.input s).Contains q ↔ (fields l r).Contains q := by
  rw [MsgFinish.ARM64.input,h.src,h.length,g.count]
  rfl

theorem write (q : Address) : (MsgFinish.ARM64.output s).Contains q ↔ (message l r).Contains q := by
  rw [MsgFinish.ARM64.output,h.dst,h.length,g.count]
  rfl

theorem size : (MsgFinish.ARM64.output s).size = extent r := by
  rw [MsgFinish.ARM64.output,h.length,g.count]
  rfl

theorem scratch_in {q} (hit : (MsgFinish.ARM64.input s).Contains q) : l.scratch.Contains q :=
  g.source.2 q ((h.read g q).mp hit)

theorem scratch_out {q} (hit : (MsgFinish.ARM64.output s).Contains q) : l.scratch.Contains q :=
  g.destination.2 q (g.prefixBytes.2 q ((h.write g q).mp hit))

omit g in
theorem room : 96 ≤ l.depth := by
  rw [Layout.depth_exact,h.arch]
  decide

theorem stack_in {q} (hit : (MsgFinish.ARM64.stack s).Contains q) : l.stack.Contains q := by
  apply (g.below h.room).2
  change (⟨s.sp - 96#64,96⟩ : Region).Contains q at hit
  rw [h.sp] at hit
  exact hit

theorem aligned : s.sp.toNat % 16 = 0 := by
  rw [h.sp,g.valid.stackAlign,Layout.linkBytes,h.arch]
  rfl

theorem lengthFits : MsgFinish.fits (MsgFinish.ARM64.length s).toNat := by
  rw [h.length,g.count]
  exact g.content.room

end Args
end Discv5.Reply.ARM64
