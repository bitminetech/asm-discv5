import ImportedProofs.Discv5Reply.Space
import Proofs.Discv5ReplyX86_64Calls
import Equal.Discv5MsgFinishX86_64
import Equal.Discv5SendMessageX86_64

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

structure Links : Prop where
  finish : Equal MsgFinish.X86_64.requirements
  send : Equal SendMessage.X86_64.requirements
  targets : ∀ k : Site, callSiteMatches k = true

theorem links : Links :=
  ⟨X86_64.discv5_msg_finish.equal,X86_64.discv5_send_message.equal,
    every_call_site_exact⟩

structure Args (l : Layout) (r : Request) (s : Cpu) : Prop where
  arch : l.isa = .x86_64
  sp : s.regs.rsp = l.sp
  work : MsgFinish.X86_64.scratch s = l.scratch.base
  kind : MsgFinish.X86_64.kind s = r.kind
  length : MsgFinish.X86_64.length s = BitVec.ofNat 64 r.payload.length

namespace Args
variable (h : Args l r s) (g : Space l i r code)
include h

theorem src : MsgFinish.X86_64.source s = (payload l).base := by
  rw [MsgFinish.X86_64.source,h.work]
  rfl

theorem dst : MsgFinish.X86_64.destination s = l.plaintext.base := by
  rw [MsgFinish.X86_64.destination,h.work]
  rfl

include g

theorem read (q : Address) : (MsgFinish.X86_64.input s).Contains q ↔ (fields l r).Contains q := by
  rw [MsgFinish.X86_64.input,h.src,h.length,g.count]
  rfl

theorem write (q : Address) : (MsgFinish.X86_64.output s).Contains q ↔ (message l r).Contains q := by
  rw [MsgFinish.X86_64.output,h.dst,h.length,g.count]
  rfl

theorem size : (MsgFinish.X86_64.output s).size = extent r := by
  rw [MsgFinish.X86_64.output,h.length,g.count]
  rfl

theorem scratch_in {q} (hit : (MsgFinish.X86_64.input s).Contains q) : l.scratch.Contains q :=
  g.source.2 q ((h.read g q).mp hit)

theorem scratch_out {q} (hit : (MsgFinish.X86_64.output s).Contains q) : l.scratch.Contains q :=
  g.destination.2 q (g.prefixBytes.2 q ((h.write g q).mp hit))

omit g in
theorem room : 64 ≤ l.depth := by
  rw [Layout.depth_exact,h.arch]
  decide

theorem stack_in {q} (hit : (MsgFinish.X86_64.stack s).Contains q) : l.stack.Contains q := by
  apply (g.below h.room).2
  change (⟨s.regs.rsp - 64#64,64⟩ : Region).Contains q at hit
  rw [h.sp] at hit
  exact hit

theorem aligned : s.regs.rsp.toNat % 16 = 8 := by
  rw [h.sp,g.valid.stackAlign,Layout.linkBytes,h.arch]
  rfl

theorem lengthFits : MsgFinish.fits (MsgFinish.X86_64.length s).toNat := by
  rw [h.length,g.count]
  exact g.content.room

end Args
end Discv5.Reply.X86_64
