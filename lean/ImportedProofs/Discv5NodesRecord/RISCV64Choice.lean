import ImportedProofs.Discv5NodesRecord.RISCV64Promote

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

/-- The lookup path records every child observation, including a rejected
    allocation in EmitFound. -/
inductive LookupHistory where
  | absent
  | known (find : List CandidateFind.RISCV64.Event)
  | fresh (find : List CandidateFind.RISCV64.Event) (emit : EmitFound.RISCV64.Transcript) (insert : List CandidateInsert.RISCV64.Access)

def LookupHistory.nested : LookupHistory → Nat
  | .absent => 0
  | .known f => f.length
  | .fresh f e i => f.length + e.length + i.length

def LookupHistory.wrapper (l : Layout) (base : Address) : LookupHistory → List Access
  | .absent => lookupBranchTrace base
  | .known _ => lookupBranchTrace base ++ findTrace base ++ findBranchTrace base
  | .fresh _ _ _ => lookupBranchTrace base ++ findTrace base ++ findBranchTrace base ++
      emitTrace base ++ countTrace l base ++ insertTrace base

def SearchRun (_w : LookupLoad l p base s) (u t : Machine) (trace : List CandidateFind.RISCV64.Event) : Prop :=
    let c := sendFind l base u
    CandidateFind.RISCV64.Entry p c (childPC base .find) ∧
    ∃ b, BodyReplay base (link s) u (findTrace base) c ∧
      CandidateFind.RISCV64.Completed (childPC base .find) c b trace ∧
      trace.length ≤ CandidateFind.RISCV64.bound ∧
      DataSame l (reader p b) (reader p u) ∧
      ∃ word : Address, (b.regs.get? .x10 = some word) ∧
      (word ≠ 0 ↔ seenAt l (reader p u) = true) ∧
      t = findBranch base word b ∧
      BodyReplay base (link s) b (findBranchTrace base) t ∧ t.mem = b.mem ∧
      Unchanged l (reader p t) (reader p s)

def RecordRun (d : Descriptor l) (r : ENRDecode.CheckedRecord) (_w : LookupLoad l p base s) (u t : Machine) (trace : EmitFound.RISCV64.Transcript)
    (insertions : List CandidateInsert.RISCV64.Access) : Prop :=
    let start := (sendEmit l base u)
    EmitFound.RISCV64.Entry p l.actions.size start (childPC base .emit) ∧
    ∃ b, BodyReplay base (link s) u (emitTrace base) start ∧
      EmitFound.RISCV64.Completed (childPC base .emit) start b trace ∧
      trace.length ≤ 5000 ∧
      Buffered d p base s b r 118 ∧ InputsSame l (reader p b) (reader p u) ∧
      Encodes (EmitFound.RISCV64.targetContents p start) (decodedId r) ∧ EmitFound.RISCV64.Result p start b r.record ∧
      Action.RISCV64.buffer p start = l.actions.base ∧
      Action.RISCV64.capacity p start = l.actions.size ∧
      Action.RISCV64.used p start = usedAt l (reader p s) ∧
      peerCount (reader p b) l.lookup ≤ 16 ∧
      lookupAt (reader p b) l.lookup = lookupAt (reader p s) l.lookup ∧
      let n := (lookupAt (reader p b) l.lookup).found
      let mid := counted l p base n b
      BodyReplay base (link s) b (countTrace l base) mid ∧
        Buffered d p base s mid r 121 ∧ RowFrame l (reader p mid) (reader p b) ∧
        lookupAt (reader p mid) l.lookup = {lookupAt (reader p b) l.lookup with found := n+1#64} ∧
        let c := (sendInsert l base mid)
        CandidateInsert.RISCV64.Entry p c (childPC base .insert) ∧
        BodyReplay base (link s) mid (insertTrace base) c ∧
          CandidateInsert.RISCV64.Completed (childPC base .insert) c t insertions ∧
          insertions.length ≤ 26000 ∧
          Buffered d p base s t r 125 ∧ DataSame l (reader p c) (reader p mid) ∧
          RowFrame l (reader p t) (reader p mid) ∧
          lookupAt (reader p t) l.lookup = {lookupAt (reader p c) l.lookup with
            active := (insertion (reader p c) l.selfId.base l.lookup l.view.base).2}

/-- Control transfers and callee contracts up to the routing call. -/
inductive LookupRun (r : ENRDecode.CheckedRecord) (w : WriteLoad d p base s) (u : Machine) : LookupHistory → Machine → Prop where
  | absent (slot : l.lookupIndex = none)
      (next : Buffered d p base s (lookupBranch base l.lookup u) r 125) :
      LookupRun r w u .absent (lookupBranch base l.lookup u)
  | known {idx trace t} (slot : l.lookupIndex = some idx)
      (beginSearch : Buffered d p base s (lookupBranch base l.lookup u) r 112)
      (search : SearchRun (w.lookup idx slot) (lookupBranch base l.lookup u) t trace)
      (next : Buffered d p base s t r 125) (seen : seenAt l (reader p t) = true) :
      LookupRun r w u (.known trace) t
  | fresh {idx trace z emitted inserted t} (slot : l.lookupIndex = some idx)
      (beginSearch : Buffered d p base s (lookupBranch base l.lookup u) r 112)
      (search : SearchRun (w.lookup idx slot) (lookupBranch base l.lookup u) z trace)
      (newPeer : Buffered d p base s z r 116) (unseen : seenAt l (reader p z) = false)
      (recorded : RecordRun d r (w.lookup idx slot) z t emitted inserted) :
      LookupRun r w u (.fresh trace emitted inserted) t

def Selection (r : ENRDecode.CheckedRecord) (w : WriteLoad d p base s) (u : Machine) (history : LookupHistory) (out : Machine) : Prop :=
    let t := lookupBranch base l.lookup u
    BodyReplay base (link s) u (lookupBranchTrace base) t ∧ t.mem = u.mem ∧
      Unchanged l (reader p t) (reader p s) ∧
      LookupRun r w u history out

end Discv5.NodesRecord.RISCV64
