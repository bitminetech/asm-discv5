import ImportedProofs.Discv5NodesPack.ARM64Sent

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
variable {u : State}

theorem Sent.entry (o : Start l I R flag code initial) (w : Sent l code initial flag r i n s u)
    {input : Input} {ctx : SendMessage.ARM64.Context l input (Reply.loan l (NodesSend.loan l (loan l code)))}
    (eq : input = prepare i (packet r))
    (grant : ∃ v : l.Valid input, NodesSend.ARM64.PackHost v (packet r) ctx u) :
    NodesSend.ARM64.Entry (packet r) ctx u := by
  subst input
  obtain ⟨v,g⟩ := grant
  have d := w.mem.inputs
  have width : (NodesSend.outer l).bytes = 96 := by
    change (Reply.upper l).bytes = _
    rw [Reply.upper,o.arch]
  have lower : 96 ≤ (u.sp).toNat := by
    rw [w.args.sp,o.space.level_nat,width]
    omega
  have stackEq : (stack u).base = NodesSend.level l := by
    unfold stack
    dsimp only
    rw [w.args.sp,level,width]
    exact BitVec.add_sub_cancel _ _
  have frame : NodesSend.outer l = ⟨(stack u).base,96⟩ := by
    unfold NodesSend.outer Reply.upper Layout.linkBytes
    rw [← stackEq,o.arch]
    change (⟨(stack u).base+0#64,_⟩ : Crypto.Baseline.Region) = _
    rw [BitVec.add_zero]
  have disj : (stack u).Disjoint (NodesSend.ARM64.callerCode u) := by
    intro q hit text
    apply o.space.separate q (g.image q text)
    rw [frame]
    exact hit
  have save : NodesSend.ARM64.SaveEntry u :=
    ⟨w.args.live,g.callerImage,g.callerCodeValid,lower,w.args.align o.space d.valid,
      g.stackWrite,disj,g.continuationSeparate⟩
  have start : NodesSend.ARM64.Start l (prepare i (packet r)) (packet r) (loan l code) u :=
    ⟨o.space.child d,save,o.arch,stackEq,w.work,w.lo,w.hi,w.total,w.size,
      before_prepare d.data.before _,⟨d.data.parsed.size,d.data.parsed.bytes⟩,
      packet_source d.data.source,g.image⟩
  exact g.join start

end Discv5.NodesPack.ARM64
