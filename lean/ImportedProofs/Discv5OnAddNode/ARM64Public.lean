import ImportedProofs.Discv5OnAddNode.ARM64DecoderTrace
import ImportedProofs.Discv5OnAddNode.ARM64RoutingTrace
import ImportedProofs.Discv5OnAddNode.ARM64Complete

namespace Discv5.OnAddNode.ARM64
open Discv5.Baseline
open Arm64 Crypto.ARM64.Imported
open Discv5.Bucket.ARM64 (Access continuation)
open Discv5.ENRDecode.ARM64 (Invocation ScheduledResult instructionCeiling)
open Discv5.Hash.ARM64 (stationary)

set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {l : Layout} {s : State} {images : Binding} {t : State}
    {e : Entry l s images} {f : Entry l t images}
    {ba bb : List Copy.ARM64.Observation} {ea eb : List InstructionObservation} {u w : State}

/-- The event allocation and wire, loader mapping and routing decision inputs
    are public. Private scratch, saved stack cells and unobserved table fields
    are not included in the comparison. -/
structure SameInput (e : Entry l s images) (f : Entry l t images) : Prop where
  regs : CPUProjection s = CPUProjection t
  pc : s.pc = t.pc
  visible : ∀ p, (deployment l s images).immutable p → ¬l.stack.Contains p ∧
    s.mem.read8 p = t.mem.read8 p
  table : PublicTable (NodeAdd.ARM64.view s) (NodeAdd.ARM64.view t)

private theorem skipped (a : Front e ba ea u) (bad : ¬(u.readReg64 .x0 = 0#64)) :
    accepted l.wire = none := by
  exact a.resumed.result.skip bad

/-- The decoder comparison is at the two actual machine inputs reached
    after the copy. Both executions must end at their first return. -/
def PairedCall (_a : Front e ba ea u) (_b : Front f bb eb w) : Prop :=
  ea = eb

private theorem paired_call (same : SameInput e f) (a : Front e ba ea u) (b : Front f bb eb w) :
    PairedCall a b :=
  decoder_trace a b same.regs same.visible

inductive PairedTrace (e : Entry l s images) (f : Entry l t images) : History → History → Prop where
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
      cases copy_trace a b same.pc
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
      cases copy_trace a b same.pc
      cases routing_trace call call' entry entry' same.pc same.table child child'
      exact .routed a b (paired_call same a b)

theorem pair_wrapper (same : SameInput e f) (pair : PairedTrace e f ha hb) :
    ha.wrapper l s = hb.wrapper l t := by
  cases pair <;> exact wrapper_trace e f same.pc _

theorem pair_history (pair : PairedTrace e f ha hb) : ha = hb := by
  cases pair with
  | oversized => rfl
  | rejected _ _ eq | routed _ _ eq => unfold PairedCall at eq; cases eq; rfl

end Discv5.OnAddNode.ARM64
