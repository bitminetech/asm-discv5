import Proofs.Discv5NodesRecordRISCV64EmitLoad
import Equal.Discv5EmitFoundRISCV64
import Equal.Discv5ActionRISCV64
import Equal.Discv5ZeroRISCV64
import Equal.Discv5CopyRISCV64
import ImportedProofs.Discv5NodesRecord.RISCV64Queue

namespace Discv5.NodesRecord.RISCV64
open Discv5.Baseline
open Discv5.ENRDecode (decompressKey verifySignature)
open Discv5.OnAddNode.RISCV64 (atBase)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.NodeAdd.RISCV64 (Kept branchState)

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {l : Layout} {d : Descriptor l} {p : Placement} {base : Address} {s u : Machine}

open Discv5.OnAddNode (RecordAt Published selected)

open Discv5.OnAddNode.RISCV64 (reader)
open Discv5.NodeAdd.RISCV64 (endpointPlacement)

variable {r : ENRDecode.CheckedRecord}

variable {q : Request}

theorem Buffered.publish (resume : Buffered d p base s u r 116) (v : l.Valid)
    (h : HeaderEntry l p s base) (loan : ReturnLoad l p base s)
    (aligned : Sail.BitVec.access (childPC base .emit) 0 = 0#1)
    (apart : ∀ a b, l.workspace.Contains a ∨ l.stateRegion.Contains a →
      l.childStack.Contains b ∨ l.actions.Contains b → p.physical a ≠ p.physical b)
    (init : Initial l (reader p s) q)
    (before : Unchanged l (reader p u) (reader p s))
    {idx : Nat} (slot : l.lookupIndex = some idx)
    (ready : QueueReady l (reader p s))
    (load : EmitLoad l p s base) :
    let c := (sendEmit l base u)
    EmitFound.RISCV64.Entry p l.actions.size c (childPC base .emit) ∧
    ∃ t trace, BodyReplay base (link s) u (emitTrace base) c ∧
      EmitFound.RISCV64.Completed (childPC base .emit) c t trace ∧
      trace.length ≤ 5000 ∧
      Buffered d p base s t r 118 ∧ InputsSame l (reader p t) (reader p u) ∧
      Encodes (EmitFound.RISCV64.targetContents p c) (decodedId r) ∧ EmitFound.RISCV64.Result p c t r.record ∧
      Action.RISCV64.buffer p c = l.actions.base ∧
      Action.RISCV64.capacity p c = l.actions.size ∧
      Action.RISCV64.used p c = usedAt l (reader p s) ∧
      peerCount (reader p t) l.lookup ≤ 16 ∧
      lookupAt (reader p t) l.lookup = lookupAt (reader p s) l.lookup := by
  obtain ⟨buf,cap,used⟩ := Buffered.queue (base := base) v init before
  have run := Buffered.emit RISCV64.discv5_emit_found.equal resume v h loan aligned apart buf cap ready used load
  generalize sendEmit l base u = child at run buf cap used ⊢
  obtain ⟨entry,t,trace,path,done,bound,next,same,identity,result⟩ := run
  have row := same.before_lookup v init slot before
  have limit : peerCount (reader p t) l.lookup ≤ 16 := by
    rw [lookup_count (l := l) (m := reader p t) (n := reader p s) (congrArg Lookup.active row)]
    exact init.limit idx slot
  exact ⟨entry,t,trace,path,done,bound,next,same,identity,result,buf,cap,used,limit,row⟩

end Discv5.NodesRecord.RISCV64
