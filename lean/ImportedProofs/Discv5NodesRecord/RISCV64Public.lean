import ImportedProofs.Discv5NodesRecord.RISCV64FilterTrace
import ImportedProofs.Discv5NodesRecord.RISCV64DecoderTrace
import ImportedProofs.Discv5NodesRecord.RISCV64Every

namespace Discv5.NodesRecord.RISCV64
open Discv5.Baseline
open LeanRV64D Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view stack Access OrdinaryWordWrite savedGpr)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.ENRDecode.RISCV64 (Lane LinkedImage Finished Trace decoderBound)
open Crypto.RISCV64 (CPU)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.RISCV64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)
open Discv5.NodeAdd.RISCV64 (endpointPlacement)

variable {l : Layout} {d : Descriptor l} {p : Placement} {base : Address} {s : Machine} {linked : LinkedImage} {u t : Machine} {r : ENRDecode.CheckedRecord} {q : Request}


variable {e : Entry l p base s linked} {f : Entry l p base t linked} {w : Machine}

/-- Public inputs agree on the descriptor and wire, execution context, active
    routing decisions, lookup identifiers and reserved queue length. -/
structure SameInput (e : Entry l p base s linked) (f : Entry l p base t linked) : Prop where
  regs : ∀ i, Crypto.RISCV64.SailPort.readGpr s i = Crypto.RISCV64.SailPort.readGpr t i
  item : e.item = f.item
  request : e.request = f.request
  table : OnAddNode.RISCV64.PublicTable ((reader p s).table l.workspace.base) ((reader p t).table l.workspace.base)
  rows : ∀ i, l.lookupIndex = some i → RowPublic l (reader p s) (reader p t)
  used : usedAt l (reader p s) = usedAt l (reader p t)

theorem SameInput.compare (same : SameInput e f) : Comparison l p base s t e.request :=
  ⟨e.valid,e.header,f.header,e.init,by rw [same.request]; exact f.init,
    same.table,same.rows,same.used⟩

variable {ca : FrontLoad d p base s linked} {cb : FrontLoad d p base t linked}
    {ba bb : List Copy.RISCV64.Access} {ea eb : Trace}

theorem Front.skipped (a : Front ca ba ea u) (bad : ∃ status, u.regs.get? .x10 = some status ∧ status ≠ 0#64) :
    OnAddNode.selected decompressKey verifySignature d.wire = none := by
  obtain ⟨value,reg,ne⟩ := bad
  obtain ⟨status,read,dec⟩ := a.resumed.result
  exact dec.skip (fun h => ne (Option.some.inj (reg.symm.trans (read.trans (congrArg some h)))))

/-- The decoder comparison is at the two actual machine inputs reached
    after the copy. Both executions must end at their first return. -/
def PairedCall (a : Front ca ba ea u) (b : Front cb bb eb w) : Prop :=
  ∃ tr : Trace, ∃ left right x y, tr.steps ≤ decoderBound linked ∧
    a.lane.Scheduled 0 tr left x ∧ Finished a.lane left x ∧
    b.lane.Scheduled 0 tr right y ∧ Finished b.lane right y

theorem SameInput.decoder (same : SameInput e f)
    {ka : e.item = some d} {kb : f.item = some d} {small : d.wire.size ≤ 300}
    (a : Front ((e.list d ka).load small).e ba ea u) (b : Front ((f.list d kb).load small).e bb eb w) :
    PairedCall a b := by
  exact decoder_trace a b same.regs

inductive PairedTrace (e : Entry l p base s linked) (f : Entry l p base t linked) :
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

end Discv5.NodesRecord.RISCV64
