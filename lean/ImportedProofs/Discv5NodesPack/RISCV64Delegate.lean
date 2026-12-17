import ImportedProofs.Discv5NodesPack.RISCV64Sent

noncomputable section

namespace Discv5.NodesPack.RISCV64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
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

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}


open PacketEncode.RISCV64 (fixedRegs)

variable {n k : Nat} {j : SiteIndex} {R : Request} {I : Input}
variable {u : Machine}

theorem Sent.saved (w : Sent p base l code initial flag r i n s u) : ∀ j < 13, ∃ v, savedGpr u j = some v := by
  have h := w.regs
  intro j hj
  match j with
  | 0 => exact ⟨_,w.back⟩
  | 1 => exact h.carried.x8
  | 2 => exact ⟨_,h.limit⟩
  | 3 => exact ⟨_,h.mode⟩
  | 4 => exact ⟨_,h.total⟩
  | 5 => exact ⟨_,h.idx⟩
  | 6 => exact ⟨_,h.packets⟩
  | 7 => exact ⟨_,w.start⟩
  | 8 => exact ⟨_,w.used⟩
  | 9 => exact h.carried.x24
  | 10 => exact h.carried.x25
  | 11 => exact ⟨_,h.work⟩
  | 12 => exact h.carried.x27
  | _ + 13 => omega

theorem Sent.entry (o : Start p base l I R flag code initial) (w : Sent p base l code initial flag r i n s u)
    {input : Input} {ctx : SendMessage.RISCV64.Context p l input (Reply.loan l (NodesSend.loan l (loan l code)))}
    (eq : input = prepare i (packet r))
    (grant : ∃ v : l.Valid input, NodesSend.RISCV64.PackHost (childPC base .send) v (packet r) ctx u) :
    NodesSend.RISCV64.Entry (childPC base .send) (packet r) ctx u := by
  subst input
  obtain ⟨v,g⟩ := grant
  have d := w.mem.inputs
  have width : (NodesSend.outer l).bytes = 112 := by
    change (Reply.upper l).bytes = _
    rw [Reply.upper,o.arch]
  have lower : 112 ≤ (stackPointer u).toNat := by
    rw [w.args.sp,o.space.level_nat,width]
    omega
  have stackEq : (stack u).base = NodesSend.level l := by
    unfold stack
    dsimp only
    rw [w.args.sp,level,width]
    exact BitVec.add_sub_cancel _ _
  have save : NodesSend.RISCV64.SaveEntry p u (childPC base .send) :=
    ⟨w.target,w.args.known,lower,w.args.align o.space d.valid,w.saved,g.callerValid,
      g.alignment,g.outside,g.callerLoaded,g.profile,g.fetchRam,g.stackWriteRam,g.normal,g.contiguous,g.disjoint⟩
  have start : NodesSend.RISCV64.Start p (childPC base .send) l (prepare i (packet r)) (packet r) (loan l code) u :=
    ⟨o.space.child d,save,o.arch,stackEq,w.work,w.lo,w.hi,w.total,w.size,
      before_prepare d.data.before _,⟨d.data.parsed.size,d.data.parsed.bytes⟩,
      packet_source d.data.source,g.image,o.distinct,g.aligned,g.region⟩
  exact g.join start

end Discv5.NodesPack.RISCV64
