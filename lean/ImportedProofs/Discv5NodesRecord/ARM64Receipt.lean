import ImportedProofs.Discv5NodesRecord.ARM64SelectPeer

namespace Discv5.NodesRecord.ARM64
open Discv5.Baseline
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

variable {g : LookupLoad l s} {w : WriteLoad d s}
    {history : LookupHistory} {action : Option EmitFound.Record}

def Receipt (l : Layout) (s : State) (r : ENRDecode.CheckedRecord)
    (history : LookupHistory) (t : State) (action : Option EmitFound.Record) : Prop :=
  match history with
  | .absent | .known _ => action = none ∧ QueueSame l (reader t) (reader s)
  | .fresh _ events _ =>
    ∃ start b, (EmitFound.ARM64.Entry l.actions.size start ∧
      EmitFound.ARM64.Completed start b events) ∧
      QueueSame l (reader start) (reader s) ∧
      Encodes (EmitFound.ARM64.idBytes start) (decodedId r) ∧ EmitFound.ARM64.Result start b r.record ∧
      Action.ARM64.buffer start = l.actions.base ∧
      Action.ARM64.capacity start = l.actions.size ∧
      Action.ARM64.used start = usedAt l (reader s) ∧
      action = (EmitFound.reference l.actions.size (usedAt l (reader s)) (EmitFound.ARM64.idBytes start) r.record) ∧
      QueueSame l (reader t) (reader b)

theorem Receipt.transfer {z : State} (receipt : Receipt l s r history t action)
    (same : QueueSame l (reader z) (reader t)) : Receipt l s r history z action := by
  cases history with
  | absent | known => exact ⟨receipt.1,same.trans receipt.2⟩
  | fresh =>
    obtain ⟨start,b,done,prior,identity,result,buf,cap,used,eq,kept⟩ := receipt
    exact ⟨start,b,done,prior,identity,result,buf,cap,used,eq,same.trans kept⟩

theorem Buffered.queue_before (_resume : Buffered d s u r 97)
    (_v : l.Valid) (_h : HeaderEntry l s) (before : Unchanged l (reader u) (reader s)) :
    QueueSame l (reader (sendEmit l s.pc u)) (reader s) := by
  exact fun a hit => before a (.inr (.inr hit))

theorem SearchRun.stable {f : List CandidateFind.ARM64.Access} (run : SearchRun g u t f) :
    Unchanged l (reader t) (reader s) ∧ f.length ≤ CandidateFind.ARM64.bound := by
  obtain ⟨_,_,_,_,bound,_,_,_,_,_,_,_,same⟩ := run
  exact ⟨same,bound⟩

end Discv5.NodesRecord.ARM64
