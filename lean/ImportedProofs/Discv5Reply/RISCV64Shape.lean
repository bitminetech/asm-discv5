import ImportedProofs.Discv5Reply.Space
import Proofs.Discv5ReplyRISCV64Calls
import Equal.Discv5MsgFinishRISCV64
import Equal.Discv5SendMessageRISCV64

noncomputable section

namespace Discv5.Reply.RISCV64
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

structure Links : Prop where
  finish : Equal MsgFinish.RISCV64.requirements
  send : Equal SendMessage.RISCV64.requirements
  targets : ∀ k ∈ sites, callSiteMatches k = true

theorem links : Links :=
  ⟨RISCV64.discv5_msg_finish.equal,RISCV64.discv5_send_message.equal,
    fun _ h => every_call_site_exact h⟩

structure Args (l : Layout) (r : Request) (s : Machine) : Prop where
  arch : l.isa = .riscv64
  sp : (stackPointer s) = l.sp
  work : MsgFinish.RISCV64.scratch s = l.scratch.base
  kind : MsgFinish.RISCV64.kind s = r.kind
  length : MsgFinish.RISCV64.length s = BitVec.ofNat 64 r.payload.length

namespace Args
variable (h : Args l r s) (g : Space l i r code)
include h

theorem src : MsgFinish.RISCV64.source s = (payload l).base := by
  rw [MsgFinish.RISCV64.source,h.work]
  rfl

theorem dst : MsgFinish.RISCV64.destination s = l.plaintext.base := by
  rw [MsgFinish.RISCV64.destination,h.work]
  rfl

include g

theorem read (q : Address) : (MsgFinish.RISCV64.input s).Contains q ↔ (fields l r).Contains q := by
  rw [MsgFinish.RISCV64.input,h.src,h.length,g.count]
  rfl

theorem write (q : Address) : (MsgFinish.RISCV64.output s).Contains q ↔ (message l r).Contains q := by
  rw [MsgFinish.RISCV64.output,h.dst,h.length,g.count]
  rfl

theorem size : (MsgFinish.RISCV64.output s).size = extent r := by
  rw [MsgFinish.RISCV64.output,h.length,g.count]
  rfl

theorem scratch_in {q} (hit : (MsgFinish.RISCV64.input s).Contains q) : l.scratch.Contains q :=
  g.source.2 q ((h.read g q).mp hit)

theorem scratch_out {q} (hit : (MsgFinish.RISCV64.output s).Contains q) : l.scratch.Contains q :=
  g.destination.2 q (g.prefixBytes.2 q ((h.write g q).mp hit))

omit g in
theorem room : 112 ≤ l.depth := by
  rw [Layout.depth_exact,h.arch]
  decide

theorem stack_in {q} (hit : (MsgFinish.RISCV64.stack s).Contains q) : l.stack.Contains q := by
  apply (g.below h.room).2
  change (⟨(stackPointer s) - 112#64,112⟩ : Region).Contains q at hit
  rw [h.sp] at hit
  exact hit

theorem aligned : (stackPointer s).toNat % 16 = 0 := by
  rw [h.sp,g.valid.stackAlign,Layout.linkBytes,h.arch]
  rfl

theorem lengthFits : MsgFinish.fits (MsgFinish.RISCV64.length s).toNat := by
  rw [h.length,g.count]
  exact g.content.room

end Args
end Discv5.Reply.RISCV64
