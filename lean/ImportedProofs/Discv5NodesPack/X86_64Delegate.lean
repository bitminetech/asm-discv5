import ImportedProofs.Discv5NodesPack.X86_64Sent

namespace Discv5.NodesPack.X86_64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}


open PacketEncode.X86_64 (fixedRegs)

variable {n k : Nat} {j : Site} {R : Request} {I : Input}
variable {auth : MsgFinish.X86_64.Authority}
variable {u : Cpu}

theorem Sent.entry (o : Start l I R flag code initial) (w : Sent l code initial flag r i n s u)
    {input : Input} {ctx : SendMessage.X86_64.Context l input (Reply.loan l (NodesSend.loan l (loan l code)))}
    (eq : input = prepare i (packet r))
    (grant : ∃ v : l.Valid input, NodesSend.X86_64.PackHost auth v (packet r) ctx u) :
    NodesSend.X86_64.Entry auth (packet r) ctx u := by
  subst input
  obtain ⟨v,g⟩ := grant
  have d := w.mem.inputs
  have width : (NodesSend.outer l).bytes = 64 := by
    change (Reply.upper l).bytes = _
    rw [Reply.upper,o.arch]
  have lower : 64 ≤ (u.regs.rsp).toNat := by
    rw [w.args.sp,o.space.level_nat,width]
    omega
  have stackEq : (NodesSend.X86_64.stack u).base - 8#64 = NodesSend.level l := by
    unfold NodesSend.X86_64.stack
    dsimp only
    rw [w.args.sp,level,width]
    have cancel (z : BitVec 64) : z + 64#64 - 56#64 - 8#64 = z := by
      clear * - z
      bv_decide
    exact cancel _
  have frame : NodesSend.outer l = ⟨(NodesSend.X86_64.stack u).base,64⟩ := by
    unfold NodesSend.outer Reply.upper Layout.linkBytes
    rw [← stackEq,o.arch]
    change (⟨(NodesSend.X86_64.stack u).base-8#64+8#64,_⟩ : Crypto.Baseline.Region) = _
    rw [BitVec.sub_add_cancel]
  have disj : (NodesSend.X86_64.stack u).Disjoint (NodesSend.X86_64.callerCode u) := by
    intro q hit text
    apply o.space.separate q (g.image q text)
    rw [frame]
    exact ⟨hit.1,Nat.lt_of_lt_of_le hit.2 (Nat.add_le_add_left (by decide : 56 ≤ 64) _)⟩
  have save : NodesSend.X86_64.SaveEntry u :=
    ⟨w.args.live,g.ownImage,g.codeValid,by omega,disj,g.returnOutside⟩
  have start : NodesSend.X86_64.Start l (prepare i (packet r)) (packet r) (loan l code) u :=
    ⟨g.exitValid,g.loopValid,o.space.child d,save,o.arch,stackEq,w.work,w.lo,w.hi,w.total,w.size,
      before_prepare d.data.before _,⟨d.data.parsed.size,d.data.parsed.bytes⟩,
      packet_source d.data.source,g.image,w.args.direction,g.child,g.back⟩
  exact g.join start

end Discv5.NodesPack.X86_64
