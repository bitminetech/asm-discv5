import ImportedProofs.Discv5RequestsResend.RISCV64Dispatch
noncomputable section

namespace Discv5.RequestsResend.RISCV64
open RequestDispatch
open Reply (upper)
open RequestDispatch.RISCV64
open SendMessage (Layout Input Word)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {a : Fin 32} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {j : Fin 32}

variable {c : Driver p base l i a code initial}

open SendMessage.RISCV64 (extend_data extend_put populated_slots)
open private Discv5.Requirements.ByteEqual.RISCV64.canonical_replay from Equal.Discv5ByteEqualRISCV64

theorem compare_ambient {xs} (en : Requirements.ByteEqual.RISCV64.Entry (view p s) s)
    (run : Requirements.ByteEqual.RISCV64.Completed s t xs) :
    PacketEncode.RISCV64.Ambient p s t := by
  obtain ⟨u,path,kept,returned,_⟩ := Discv5.Requirements.ByteEqual.RISCV64.canonical_replay en
  obtain ⟨_,_,complete⟩ := path.match_prefix en.returnOutside returned run.1
  have same := (complete run.2).2
  subst u
  refine ⟨?_,kept.registers _ rfl,kept.registers _ rfl,
    populated_slots (fun r _ => path.present r),.same kept.memory,
    kept.tags,kept.output,kept.counter,kept.choice⟩
  intro r outside
  apply kept.registers
  cases r <;> first | rfl | exact False.elim (by revert outside; decide)

theorem node_rule (o : Start p base l i a code initial)
    (w : Inv p base l i a code initial (.node j) s) (guard : Guard p base initial s)
    (host : CompareMapping p (nodeCall s base (record l j.val).base (record l a.val).base) code) :
    Total (Step c) (Audit c) (.node j) s (Inv p base l i a code initial (.nodeResult j)) := by
  obtain ⟨h,round⟩ := w
  have hold := h.holds o
  obtain ⟨en,args⟩ := node_entry o.space hold host
  apply invoke_node o h guard en
  intro t ys run
  obtain ⟨back,saved,frame,value⟩ := node_test o.space hold args en run
  rw [round.scan.pair (off := 0) (by decide)] at value
  exact ⟨(call_stable o.space frame).actions,h.resume back saved (call_text o.space frame)
      (fun _ => PacketEncode.RISCV64.Ambient.trans
        (extend_put rfl (extend_put rfl (extend_put rfl (extend_data rfl
          (extend_data rfl (extend_data rfl (.refl _ _))))))) (compare_ambient en run)),
    round.push frame,value⟩

theorem endpoint_rule (o : Start p base l i a code initial)
    (w : Inv p base l i a code initial (.endpoint j) s) (guard : Guard p base initial s)
    (host : CompareMapping p (endpointCall s base (record l j.val).base (record l a.val).base) code) :
    Total (Step c) (Audit c) (.endpoint j) s (Inv p base l i a code initial (.endpointResult j)) := by
  obtain ⟨h,round⟩ := w
  have hold := h.holds o
  obtain ⟨en,args⟩ := endpoint_entry o.space hold host
  apply invoke_endpoint o h guard en
  intro t ys run
  obtain ⟨back,saved,frame,value⟩ := endpoint_test o.space hold args en run
  rw [round.scan.pair (off := 72) (by decide)] at value
  exact ⟨(call_stable o.space frame).actions,h.resume back saved (call_text o.space frame)
      (fun _ => PacketEncode.RISCV64.Ambient.trans
        (extend_put rfl (extend_put rfl (extend_put rfl (extend_data rfl
          (extend_data rfl (extend_data rfl (.refl _ _))))))) (compare_ambient en run)),
    round.push frame,value⟩


end Discv5.RequestsResend.RISCV64
