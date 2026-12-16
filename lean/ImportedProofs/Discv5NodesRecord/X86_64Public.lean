import ImportedProofs.Discv5NodesRecord.X86_64FilterTrace
import ImportedProofs.Discv5NodesRecord.X86_64DecoderTrace
import ImportedProofs.Discv5NodesRecord.X86_64Every

namespace Discv5.NodesRecord.X86_64
open Discv5.Baseline
open X86
open Discv5.NodeAdd.X86_64 (Access continuation Grants Readable Writable Executable Nonvolatile)
open Crypto.X86_64 (platformState)
open Discv5.ENRDecode.X86_64 (LinkLayout Invocation SerialResult Observation instructionBudget)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.X86_64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)

variable {l : Layout} {d : Descriptor l} {s : Cpu} {mode : LinkLayout} {u t : Cpu} {r : ENRDecode.CheckedRecord} {q : Request}


variable {e : Entry l s mode} {f : Entry l t mode} {w : Cpu}

/-- Public inputs agree on the descriptor and wire, execution context, active
    routing decisions, lookup identifiers and reserved queue length. -/
structure SameInput (e : Entry l s mode) (f : Entry l t mode) : Prop where
  regs : s.regs = t.regs
  pc : s.rip = t.rip
  item : e.item = f.item
  request : e.request = f.request
  table : OnAddNode.X86_64.PublicTable ((reader s).table l.workspace.base) ((reader t).table l.workspace.base)
  rows : ∀ i, l.lookupIndex = some i → RowPublic l (reader s) (reader t)
  used : usedAt l (reader s) = usedAt l (reader t)
  authorities : ∀ (d : Descriptor l) (ka : e.item = some d) (kb : f.item = some d)
      (small : d.wire.size ≤ 300),
    let a := ((e.list d ka).load small).e.decoder
    let b := ((f.list d kb).load small).e.decoder
    a.caller = b.caller ∧ a.point = b.point ∧ a.verify = b.verify

theorem SameInput.compare (same : SameInput e f) : Comparison l s t e.request :=
  ⟨e.valid,e.header,f.header,same.pc,e.init,by rw [same.request]; exact f.init,
    same.table,same.rows,same.used⟩

variable {ca : FrontLoad d s mode} {cb : FrontLoad d t mode}
    {ba bb : List Copy.X86_64.Observation} {ea eb : List Observation}

theorem Front.skipped (a : Front ca ba ea u) (bad : ¬(u.regs.rax = 0#64)) :
    OnAddNode.selected decompressKey verifySignature d.wire = none := by
  exact a.resumed.result.skip bad

/-- The decoder comparison is at the two actual machine inputs reached
    after the copy. Both executions must end at their first return. -/
def PairedCall (a : Front ca ba ea u) (b : Front cb bb eb w) : Prop :=
  ∃ obs x y, a.decoder.Completed obs x ∧
    SerialResult (deployment l s mode).scope a.decoder.cpu x a.decoder.wire obs ∧
    b.decoder.Completed obs y ∧
    SerialResult (deployment l t mode).scope b.decoder.cpu y b.decoder.wire obs

theorem SameInput.decoder (same : SameInput e f)
    {ka : e.item = some d} {kb : f.item = some d} {small : d.wire.size ≤ 300}
    (a : Front ((e.list d ka).load small).e ba ea u) (b : Front ((f.list d kb).load small).e bb eb w) :
    PairedCall a b := by
  obtain ⟨caller,point,verify⟩ := same.authorities d ka kb small
  exact decoder_trace a b same.regs same.pc caller point verify

inductive PairedTrace (e : Entry l s mode) (f : Entry l t mode) :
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

end Discv5.NodesRecord.X86_64
