import Proofs.Discv5NodesRecordARM64EmitLoad
import Equal.Discv5EmitFoundARM64
import Equal.Discv5ActionARM64
import Equal.Discv5ZeroARM64
import Equal.Discv5CopyARM64
import ImportedProofs.Discv5NodesRecord.ARM64Queue

namespace Discv5.NodesRecord.ARM64
open Discv5.Baseline
open Discv5.ENRDecode (decompressKey verifySignature)
open Discv5.OnAddNode.ARM64 (atBase)
open Arm64
open Discv5.Bucket.ARM64 (continuation)

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {l : Layout} {d : Descriptor l} {s u : State}

open Discv5.OnAddNode (RecordAt Published selected)

open Discv5.OnAddNode.ARM64 (reader)

variable {r : ENRDecode.CheckedRecord}

variable {q : Request}

theorem Buffered.publish (resume : Buffered d s u r 97) (v : l.Valid)
    (h : HeaderEntry l s) (loan : ReturnLoad l s)
    (init : Initial l (reader s) q)
    (before : Unchanged l (reader u) (reader s))
    {idx : Nat} (slot : l.lookupIndex = some idx)
    (ready : QueueReady l (reader s))
    (load : EmitLoad l s) :
    let c := (sendEmit l s.pc u)
    EmitFound.ARM64.Entry l.actions.size c ∧
    ∃ t trace, Replay s.pc (continuation s) u (emitTrace s.pc) c ∧
      EmitFound.ARM64.Completed c t trace ∧
      trace.length ≤ 3046 ∧
      Buffered d s t r 99 ∧ InputsSame l (reader t) (reader u) ∧
      Encodes (EmitFound.ARM64.idBytes c) (decodedId r) ∧ EmitFound.ARM64.Result c t r.record ∧
      Action.ARM64.buffer c = l.actions.base ∧
      Action.ARM64.capacity c = l.actions.size ∧
      Action.ARM64.used c = usedAt l (reader s) ∧
      peerCount (reader t) l.lookup ≤ 16 ∧
      lookupAt (reader t) l.lookup = lookupAt (reader s) l.lookup := by
  obtain ⟨buf,cap,used⟩ := Buffered.queue v init before
  have run := Buffered.emit ARM64.discv5_emit_found.equal ARM64.discv5_action.equal ARM64.discv5_copy.equal
      ARM64.discv5_zero.equal resume v h loan buf cap ready used load
  generalize sendEmit l s.pc u = child at run buf cap used ⊢
  obtain ⟨entry,t,trace,path,done,bound,next,same,identity,result⟩ := run
  have row := same.before_lookup v init slot before
  have limit : peerCount (reader t) l.lookup ≤ 16 := by
    rw [lookup_count (l := l) (m := reader t) (n := reader s) (congrArg Lookup.active row)]
    exact init.limit idx slot
  exact ⟨entry,t,trace,path,done,bound,next,same,identity,result,buf,cap,used,limit,row⟩

end Discv5.NodesRecord.ARM64
