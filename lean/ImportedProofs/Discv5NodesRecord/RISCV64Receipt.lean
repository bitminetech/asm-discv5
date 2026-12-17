import ImportedProofs.Discv5NodesRecord.RISCV64SelectPeer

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

variable {g : LookupLoad l p base s} {w : WriteLoad d p base s}
    {history : LookupHistory} {action : Option EmitFound.Record}

def Receipt (l : Layout) (p : Placement) (base : Address) (s : Machine) (r : ENRDecode.CheckedRecord)
    (history : LookupHistory) (t : Machine) (action : Option EmitFound.Record) : Prop :=
  match history with
  | .absent | .known _ => action = none ∧ QueueSame l (reader p t) (reader p s)
  | .fresh _ events _ =>
    ∃ start b, (EmitFound.RISCV64.Entry p l.actions.size start (childPC base .emit) ∧
      EmitFound.RISCV64.Cache p start r.record ∧
      EmitFound.RISCV64.Completed (childPC base .emit) start b events) ∧
      QueueSame l (reader p start) (reader p s) ∧
      Encodes (EmitFound.RISCV64.targetContents p start) (decodedId r) ∧ EmitFound.RISCV64.Result p start b r.record ∧
      Action.RISCV64.buffer p start = l.actions.base ∧
      Action.RISCV64.capacity p start = l.actions.size ∧
      Action.RISCV64.used p start = usedAt l (reader p s) ∧
      action = (EmitFound.reference l.actions.size (usedAt l (reader p s)) (EmitFound.RISCV64.targetContents p start) r.record) ∧
      QueueSame l (reader p t) (reader p b)

theorem Receipt.transfer {z : Machine} (receipt : Receipt l p base s r history t action)
    (same : QueueSame l (reader p z) (reader p t)) : Receipt l p base s r history z action := by
  cases history with
  | absent | known => exact ⟨receipt.1,same.trans receipt.2⟩
  | fresh =>
    obtain ⟨start,b,done,prior,identity,result,buf,cap,used,eq,kept⟩ := receipt
    exact ⟨start,b,done,prior,identity,result,buf,cap,used,eq,same.trans kept⟩

theorem Buffered.queue_before (_resume : Buffered d p base s u r 116)
    (_v : l.Valid) (_h : HeaderEntry l p s base) (before : Unchanged l (reader p u) (reader p s)) :
    QueueSame l (reader p (sendEmit l base u)) (reader p s) := by
  exact fun a hit => before a (.inr (.inr hit))

theorem SearchRun.stable {f : List CandidateFind.RISCV64.Event} (run : SearchRun g u t f) :
    Unchanged l (reader p t) (reader p s) ∧ f.length ≤ CandidateFind.RISCV64.bound := by
  obtain ⟨_,_,_,_,bound,_,_,_,_,_,_,_,same⟩ := run
  exact ⟨same,bound⟩

end Discv5.NodesRecord.RISCV64
