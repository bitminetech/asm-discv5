import Proofs.Discv5NodesRecordX86_64EmitLoad
import Equal.Discv5EmitFoundX86_64
import Equal.Discv5ActionX86_64
import Equal.Discv5ZeroX86_64
import Equal.Discv5CopyX86_64
import ImportedProofs.Discv5NodesRecord.X86_64Queue

namespace Discv5.NodesRecord.X86_64
open Discv5.Baseline
open Discv5.ENRDecode (decompressKey verifySignature)
open Discv5.OnAddNode.X86_64 (atBase)
open X86
open Discv5.NodeAdd.X86_64 (continuation Nonvolatile)

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {l : Layout} {d : Descriptor l} {s u : Cpu}

open Discv5.OnAddNode (RecordAt Published selected)
open Discv5.Bucket.X86_64 (offset_in writeN_outside read_write_word)

open Discv5.OnAddNode.X86_64 (reader)

variable {r : ENRDecode.CheckedRecord}

variable {q : Request}

theorem Buffered.publish (resume : Buffered d s u r 85) (v : l.Valid)
    (h : HeaderEntry l s) (loan : ReturnLoad l s)
    {g : EmitFound.X86_64.Grants} (valid : canonical (childPC s.rip .emit) = true)
    (init : Initial l (reader s) q)
    (before : Unchanged l (reader u) (reader s))
    {idx : Nat} (slot : l.lookupIndex = some idx)
    (ready : QueueReady l (reader s))
    (load : EmitLoad l g s) :
    let c := (sendEmit l s.rip u)
    EmitFound.X86_64.Entry g l.actions.size c ∧
    ∃ t trace, Replay s.rip (continuation s) u (emitTrace l s.rip) c ∧
      EmitFound.X86_64.Completed c t trace ∧
      trace.length ≤ 1000 ∧
      Buffered d s t r 87 ∧ InputsSame l (reader t) (reader u) ∧
      Encodes (EmitFound.X86_64.idBytes c) (decodedId r) ∧ EmitFound.X86_64.Result c t r.record ∧
      Action.X86_64.buffer c = l.actions.base ∧
      Action.X86_64.capacity c = l.actions.size ∧
      Action.X86_64.used c = usedAt l (reader s) ∧
      peerCount (reader t) l.lookup ≤ 16 ∧
      lookupAt (reader t) l.lookup = lookupAt (reader s) l.lookup := by
  obtain ⟨buf,cap,used⟩ := Buffered.queue resume h v init before
  have run := Buffered.emit X86_64.discv5_emit_found.equal X86_64.discv5_action.equal X86_64.discv5_copy.equal
      X86_64.discv5_zero.equal resume v h loan valid buf cap ready used load
  generalize sendEmit l s.rip u = child at run buf cap used ⊢
  obtain ⟨entry,t,trace,path,done,bound,next,same,identity,result⟩ := run
  have row := same.before_lookup v init slot before
  have limit : peerCount (reader t) l.lookup ≤ 16 := by
    rw [lookup_count (l := l) (m := reader t) (n := reader s) (congrArg Lookup.active row)]
    exact init.limit idx slot
  exact ⟨entry,t,trace,path,done,bound,next,same,identity,result,buf,cap,used,limit,row⟩

end Discv5.NodesRecord.X86_64
