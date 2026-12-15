import ImportedProofs.Discv5OnAddNode.RISCV64DecoderTrace
import ImportedProofs.Discv5OnAddNode.RISCV64RoutingTrace
import ImportedProofs.Discv5OnAddNode.RISCV64Complete

namespace Discv5.OnAddNode.RISCV64
open Discv5.Baseline
open LeanRV64D Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view Access OrdinaryWordWrite savedGpr)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.ENRDecode.RISCV64 (Lane LinkedImage Finished Trace decoderBound)
open Crypto.RISCV64 (CPU)

set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {l : Layout} {p : Placement} {base : Address} {s : Machine} {linked : LinkedImage} {t : Machine}
    {e : Entry l p base s linked} {f : Entry l p base t linked}
    {ba bb : List Copy.RISCV64.Access} {ea eb : Trace} {u w : Machine}

/-- The event allocation and wire, loader mapping and routing decision inputs
    are public. Private scratch, saved stack cells and unobserved table fields
    are not included in the comparison. -/
structure SameInput (e : Entry l p base s linked) (f : Entry l p base t linked) : Prop where
  regs : ∀ r, s.regs.get? r = t.regs.get? r
  table : PublicTable (NodeAdd.RISCV64.tableView p s) (NodeAdd.RISCV64.tableView p t)

private theorem skipped (a : Front e ba ea u) (bad : ¬(u.regs.get? .x10 = some 0#64)) :
    accepted l.wire = none := by
  obtain ⟨status,read,dec⟩ := a.resumed.result
  exact dec.skip (fun h => bad (read.trans (congrArg some h)))

/-- The decoder comparison is at the two actual machine inputs reached
    after the copy. Both executions must end at their first return. -/
def PairedCall (a : Front e ba ea u) (b : Front f bb eb w) : Prop :=
  ∃ tr : Trace, ∃ left right x y, tr.steps ≤ decoderBound linked ∧
    a.lane.Scheduled 0 tr left x ∧ Finished a.lane left x ∧
    b.lane.Scheduled 0 tr right y ∧ Finished b.lane right y

private theorem paired_call (same : SameInput e f) (a : Front e ba ea u) (b : Front f bb eb w) :
    PairedCall a b :=
  decoder_trace a b same.regs

inductive PairedTrace (e : Entry l p base s linked) (f : Entry l p base t linked) : History → History → Prop where
  | oversized : PairedTrace e f .oversized .oversized
  | rejected {bytes ea eb u w} (a : Front e bytes ea u) (b : Front f bytes eb w)
      (same : PairedCall a b) : PairedTrace e f (.rejected bytes ea) (.rejected bytes eb)
  | routed {bytes ea eb u w nodes} (a : Front e bytes ea u) (b : Front f bytes eb w)
      (same : PairedCall a b) : PairedTrace e f (.routed bytes ea nodes) (.routed bytes eb nodes)

variable {ha hb : History}

theorem pair_runs (same : SameInput e f) (left : Run e ha u) (right : Run f hb w) :
    PairedTrace e f ha hb := by
  cases left with
  | oversized large _ =>
    cases right with
    | oversized => exact .oversized
    | rejected b | routed b => exact False.elim ((Nat.not_lt.mpr b.small) large)
  | rejected a bad _ =>
    cases right with
    | oversized large _ => exact False.elim ((Nat.not_lt.mpr a.small) large)
    | rejected b _ _ =>
      cases copy_trace a b
      exact .rejected a b (paired_call same a b)
    | routed _ _ _ call _ _ _ =>
      have no := (skipped a bad).symm.trans call.selected
      contradiction
  | routed a _ _ call entry child _ =>
    cases right with
    | oversized large _ => exact False.elim ((Nat.not_lt.mpr a.small) large)
    | rejected b bad _ =>
      have no := (skipped b bad).symm.trans call.selected
      contradiction
    | routed b _ _ call' entry' child' _ =>
      cases copy_trace a b
      cases routing_trace call call' entry entry' same.table child child'
      exact .routed a b (paired_call same a b)

theorem pair_wrapper (_same : SameInput e f) (pair : PairedTrace e f ha hb) :
    ha.wrapper l s base = hb.wrapper l t base := by
  cases pair <;> exact wrapper_trace e f _

end Discv5.OnAddNode.RISCV64
