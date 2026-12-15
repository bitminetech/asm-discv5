import ImportedProofs.Discv5OnAddNode.X86_64DecoderTrace
import ImportedProofs.Discv5OnAddNode.X86_64RoutingTrace
import ImportedProofs.Discv5OnAddNode.X86_64Complete

namespace Discv5.OnAddNode.X86_64
open Discv5.Baseline
open X86
open Discv5.NodeAdd.X86_64 (Access continuation Grants Readable Writable Executable Nonvolatile)
open Crypto.X86_64 (platformState)
open Discv5.ENRDecode.X86_64 (LinkLayout Invocation SerialResult Observation instructionBudget)

set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {l : Layout} {s : Cpu} {mode : LinkLayout} {t : Cpu}
    {e : Entry l s mode} {f : Entry l t mode}
    {ba bb : List Copy.X86_64.Observation} {ea eb : List Observation} {u w : Cpu}

/-- The event allocation and wire, loader mapping and routing decision inputs
    are public. Private scratch, saved stack cells and unobserved table fields
    are not included in the comparison. -/
structure SameInput (e : Entry l s mode) (f : Entry l t mode) : Prop where
  regs : s.regs = t.regs
  pc : s.rip = t.rip
  caller : e.decoder.caller = f.decoder.caller
  point : e.decoder.point = f.decoder.point
  verify : e.decoder.verify = f.decoder.verify
  table : PublicTable (NodeAdd.X86_64.view s) (NodeAdd.X86_64.view t)

private theorem skipped (a : Front e ba ea u) (bad : ¬(u.regs.rax = 0#64)) :
    accepted l.wire = none := by
  exact a.resumed.result.skip bad

/-- The decoder comparison is at the two actual machine inputs reached
    after the copy. Both executions must end at their first return. -/
def PairedCall (a : Front e ba ea u) (b : Front f bb eb w) : Prop :=
  ∃ obs x y, a.decoder.Completed obs x ∧
    SerialResult (deployment l s mode).scope a.decoder.cpu x a.decoder.wire obs ∧
    b.decoder.Completed obs y ∧
    SerialResult (deployment l t mode).scope b.decoder.cpu y b.decoder.wire obs

private theorem paired_call (same : SameInput e f) (a : Front e ba ea u) (b : Front f bb eb w) :
    PairedCall a b :=
  decoder_trace a b same.regs same.pc same.caller same.point same.verify

inductive PairedTrace (e : Entry l s mode) (f : Entry l t mode) : History → History → Prop where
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

end Discv5.OnAddNode.X86_64
