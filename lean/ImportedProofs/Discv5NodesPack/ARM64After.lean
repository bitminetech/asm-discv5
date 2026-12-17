import ImportedProofs.Discv5NodesPack.ARM64Delegate
import ImportedProofs.Discv5NodesPack.ARM64Keep

namespace Discv5.NodesPack.ARM64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : State}


open PacketEncode.ARM64 (fixedRegs)

variable {n k : Nat} {j : Site} {R : Request} {I : Input}
variable {c : Driver l code R I}
variable {u : State}

theorem Sent.returned (o : Start l I R flag code initial) (w : Sent l code initial flag r i n s u)
    (eq : feed I R n = prepare i (packet r))
    (en : NodesSend.ARM64.Entry (packet r) (c n) u) {ys} (body : NodesSend.ARM64.Execution (c n) u ys t) :
    Inv l code initial flag (.repeat n r (after (prepare i (packet r)))) t := by
  have h := w.regs
  have abi := links.send.abi l (feed I R n) (packet r) (loan l code) (c n) u en _ _ body
  have out := (links.send.reference l (feed I R n) (packet r) (loan l code) (c n) u en _ _ body).1
  have race := links.send.concurrency l (feed I R n) (packet r) (loan l code) (c n) u en _ _ body
  have keep := NodesSend.ARM64.retains_pack en.env body
  rw [eq] at out
  have inputs := w.mem.inputs.send o.space out keep
  have all : SameBytes u.mem t.mem (outer l) :=
    ⟨o.space.valid,fun q hit => race.text q (.inr hit)⟩
  exact ⟨abi.pc.trans w.back,
    ⟨(abi.saved 28 (by decide) (by decide)).trans h.work,
    (abi.saved 22 (by decide) (by decide)).trans h.idx,
    (abi.saved 19 (by decide) (by decide)).trans h.limit,
    (abi.saved 20 (by decide) (by decide)).trans h.mode,
    (abi.saved 21 (by decide) (by decide)).trans h.total,
    (abi.saved 23 (by decide) (by decide)).trans h.packets,
    abi.fixed.trans h.fixed,
    abi.sp.trans h.sp,
    abi.running⟩,
    inputs,fun q hit => (race.text q (.inl hit)).trans (w.mem.text q hit),
    w.mem.saved.trans all⟩

end Discv5.NodesPack.ARM64
