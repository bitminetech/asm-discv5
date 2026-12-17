import ImportedProofs.Discv5NodesRecord.ARM64FilterTrace
import ImportedProofs.Discv5NodesRecord.ARM64DecoderTrace
import ImportedProofs.Discv5NodesRecord.ARM64Every

namespace Discv5.NodesRecord.ARM64
open Discv5.Baseline
open Discv5.ENRDecode.ARM64.Architectural (registers clean)
open Arm64 Crypto.ARM64.Imported
open Discv5.Bucket.ARM64 (Access continuation)
open Discv5.ENRDecode.ARM64 (Invocation ScheduledResult instructionCeiling)
open Discv5.Hash.ARM64 (stationary)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.ARM64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)

variable {l : Layout} {d : Descriptor l} {s : State} {images : Binding} {u t : State} {r : ENRDecode.CheckedRecord} {q : Request}


variable {e : Entry l s images} {f : Entry l t images} {w : State}

/-- Public inputs agree on the descriptor and wire, execution context, active
    routing decisions, lookup identifiers and reserved queue length. -/
structure SameInput (e : Entry l s images) (f : Entry l t images) : Prop where
  regs : registers s = registers t
  pc : s.pc = t.pc
  visible : ∀ p, (deployment l s images).immutable p → ¬l.stack.Contains p ∧
    s.mem.read8 p = t.mem.read8 p
  item : e.item = f.item
  request : e.request = f.request
  table : OnAddNode.ARM64.PublicTable ((reader s).table l.workspace.base) ((reader t).table l.workspace.base)
  rows : ∀ i, l.lookupIndex = some i → RowPublic l (reader s) (reader t)
  used : usedAt l (reader s) = usedAt l (reader t)

theorem SameInput.compare (same : SameInput e f) : Comparison l s t e.request :=
  ⟨e.valid,e.header,f.header,same.pc,e.init,by rw [same.request]; exact f.init,
    same.table,same.rows,same.used⟩

variable {ca : FrontLoad d s images} {cb : FrontLoad d t images}
    {ba bb : List Copy.ARM64.Observation} {ea eb : List InstructionObservation}

theorem Front.skipped (a : Front ca ba ea u) (bad : ¬(u.readReg64 .x0 = 0#64)) :
    OnAddNode.selected decompressKey verifySignature d.wire = none := by
  exact a.resumed.result.skip bad

/-- The decoder comparison is at the two actual machine inputs reached
    after the copy. Both executions must end at their first return. -/
def PairedCall (_a : Front ca ba ea u) (_b : Front cb bb eb w) : Prop :=
  ea = eb

theorem SameInput.decoder (same : SameInput e f)
    {ka : e.item = some d} {kb : f.item = some d} {small : d.wire.size ≤ 300}
    (a : Front ((e.list d ka).load small).e ba ea u) (b : Front ((f.list d kb).load small).e bb eb w) :
    PairedCall a b := by
  exact decoder_trace a b same.regs same.visible

inductive PairedTrace (e : Entry l s images) (f : Entry l t images) :
    History l → History l → Prop where
  | bytes : PairedTrace e f .bytes .bytes
  | large (d) : PairedTrace e f (.large d) (.large d)
  | rejected {d copied ea eb u w} (ka : e.item = some d) (kb : f.item = some d)
      (small : d.wire.size ≤ 300)
      (a : Front ((e.list d ka).load small).e copied ea u) (b : Front ((f.list d kb).load small).e copied eb w)
      (paired : PairedCall a b) : PairedTrace e f (.rejected d copied ea) (.rejected d copied eb)
  | checked {d copied ea eb u w} (ka : e.item = some d) (kb : f.item = some d)
      (small : d.wire.size ≤ 300)
      (a : Front ((e.list d ka).load small).e copied ea u) (b : Front ((f.list d kb).load small).e copied eb w)
      (paired : PairedCall a b) (r rest) :
      PairedTrace e f (.checked d copied ea r rest) (.checked d copied eb r rest)

end Discv5.NodesRecord.ARM64
