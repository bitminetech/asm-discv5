import ImportedProofs.Discv5NodesRecord.ARM64Promote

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

/-- The lookup path records every child observation, including a rejected
    allocation in EmitFound. -/
inductive LookupHistory where
  | absent
  | known (find : List CandidateFind.ARM64.Access)
  | fresh (find : List CandidateFind.ARM64.Access) (emit : EmitFound.ARM64.Transcript) (insert : List CandidateInsert.ARM64.Access)

def LookupHistory.nested : LookupHistory → Nat
  | .absent => 0
  | .known f => f.length
  | .fresh f e i => f.length + e.length + i.length

def LookupHistory.wrapper (l : Layout) (s : State) : LookupHistory → List Access
  | .absent => lookupBranchTrace s.pc
  | .known _ => lookupBranchTrace s.pc ++ findTrace s.pc ++ findBranchTrace s.pc
  | .fresh _ _ _ => lookupBranchTrace s.pc ++ findTrace s.pc ++ findBranchTrace s.pc ++
      emitTrace s.pc ++ countTrace l s.pc ++ insertTrace s.pc

def SearchRun (_w : LookupLoad l s) (u t : State) (trace : List CandidateFind.ARM64.Access) : Prop :=
    let c := sendFind l s.pc u
    CandidateFind.ARM64.Entry c ∧
    ∃ b, Replay s.pc (continuation s) u (findTrace s.pc) c ∧
      CandidateFind.ARM64.Completed c b trace ∧
      trace.length ≤ CandidateFind.ARM64.bound ∧
      DataSame l (reader b) (reader u) ∧
      ∃ word : Address, (b.readReg64 .x0 = word) ∧
      (word ≠ 0 ↔ seenAt l (reader u) = true) ∧
      t = findBranch s.pc b ∧
      Replay s.pc (continuation s) b (findBranchTrace s.pc) t ∧ t.mem = b.mem ∧
      Unchanged l (reader t) (reader s)

def RecordRun (d : Descriptor l) (r : ENRDecode.CheckedRecord) (_w : LookupLoad l s) (u t : State) (trace : EmitFound.ARM64.Transcript)
    (insertions : List CandidateInsert.ARM64.Access) : Prop :=
    let start := (sendEmit l s.pc u)
    EmitFound.ARM64.Entry l.actions.size start ∧
    ∃ b, Replay s.pc (continuation s) u (emitTrace s.pc) start ∧
      EmitFound.ARM64.Completed start b trace ∧
      trace.length ≤ 3046 ∧
      Buffered d s b r 99 ∧ InputsSame l (reader b) (reader u) ∧
      Encodes (EmitFound.ARM64.idBytes start) (decodedId r) ∧ EmitFound.ARM64.Result start b r.record ∧
      Action.ARM64.buffer start = l.actions.base ∧
      Action.ARM64.capacity start = l.actions.size ∧
      Action.ARM64.used start = usedAt l (reader s) ∧
      peerCount (reader b) l.lookup ≤ 16 ∧
      lookupAt (reader b) l.lookup = lookupAt (reader s) l.lookup ∧
      let n := (lookupAt (reader b) l.lookup).found
      let mid := counted l s.pc n b
      Replay s.pc (continuation s) b (countTrace l s.pc) mid ∧
        Buffered d s mid r 102 ∧ RowFrame l (reader mid) (reader b) ∧
        lookupAt (reader mid) l.lookup = {lookupAt (reader b) l.lookup with found := n+1#64} ∧
        let c := (sendInsert l s.pc mid)
        CandidateInsert.ARM64.Entry c ∧
        Replay s.pc (continuation s) mid (insertTrace s.pc) c ∧
          CandidateInsert.ARM64.Completed c t insertions ∧
          insertions.length ≤ CandidateInsert.ARM64.retirementBudget ∧
          Buffered d s t r 106 ∧ DataSame l (reader c) (reader mid) ∧
          RowFrame l (reader t) (reader mid) ∧
          lookupAt (reader t) l.lookup = {lookupAt (reader c) l.lookup with
            active := (insertion (reader c) l.selfId.base l.lookup l.view.base).2}

/-- Control transfers and callee contracts up to the routing call. -/
inductive LookupRun (r : ENRDecode.CheckedRecord) (w : WriteLoad d s) (u : State) : LookupHistory → State → Prop where
  | absent (slot : l.lookupIndex = none)
      (next : Buffered d s (lookupBranch s.pc u) r 106) :
      LookupRun r w u .absent (lookupBranch s.pc u)
  | known {idx trace t} (slot : l.lookupIndex = some idx)
      (beginSearch : Buffered d s (lookupBranch s.pc u) r 93)
      (search : SearchRun (w.lookup idx slot) (lookupBranch s.pc u) t trace)
      (next : Buffered d s t r 106) (seen : seenAt l (reader t) = true) :
      LookupRun r w u (.known trace) t
  | fresh {idx trace z emitted inserted t} (slot : l.lookupIndex = some idx)
      (beginSearch : Buffered d s (lookupBranch s.pc u) r 93)
      (search : SearchRun (w.lookup idx slot) (lookupBranch s.pc u) z trace)
      (newPeer : Buffered d s z r 97) (unseen : seenAt l (reader z) = false)
      (recorded : RecordRun d r (w.lookup idx slot) z t emitted inserted) :
      LookupRun r w u (.fresh trace emitted inserted) t

def Selection (r : ENRDecode.CheckedRecord) (w : WriteLoad d s) (u : State) (history : LookupHistory) (out : State) : Prop :=
    let t := lookupBranch s.pc u
    Replay s.pc (continuation s) u (lookupBranchTrace s.pc) t ∧ t.mem = u.mem ∧
      Unchanged l (reader t) (reader s) ∧
      LookupRun r w u history out

end Discv5.NodesRecord.ARM64
