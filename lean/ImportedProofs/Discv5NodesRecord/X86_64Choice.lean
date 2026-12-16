import ImportedProofs.Discv5NodesRecord.X86_64Promote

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

/-- The lookup path records every child observation, including a rejected
    allocation in EmitFound. -/
inductive LookupHistory where
  | absent
  | known (find : List CandidateFind.X86_64.Access)
  | fresh (find : List CandidateFind.X86_64.Access) (emit : EmitFound.X86_64.Transcript) (insert : List CandidateInsert.X86_64.Access)

def LookupHistory.nested : LookupHistory → Nat
  | .absent => 0
  | .known f => f.length
  | .fresh f e i => f.length + e.length + i.length

def LookupHistory.wrapper (l : Layout) (s : Cpu) : LookupHistory → List Access
  | .absent => lookupBranchTrace s.rip
  | .known _ => lookupBranchTrace s.rip ++ findTrace l s.rip ++ findBranchTrace s.rip
  | .fresh _ _ _ => lookupBranchTrace s.rip ++ findTrace l s.rip ++ findBranchTrace s.rip ++
      emitTrace l s.rip ++ countTrace l s.rip ++ insertTrace l s.rip

def SearchRun (w : LookupLoad l s) (u t : Cpu) (trace : List CandidateFind.X86_64.Access) : Prop :=
    let c := sendFind l s.rip u
    CandidateFind.X86_64.Entry w.findGrant c ∧
    ∃ b, Replay s.rip (continuation s) u (findTrace l s.rip) c ∧
      CandidateFind.X86_64.Completed c b trace ∧
      trace.length ≤ CandidateFind.X86_64.bound ∧
      DataSame l (reader b) (reader u) ∧
      ∃ word : Address, (b.regs.rax = word) ∧
      (word ≠ 0 ↔ seenAt l (reader u) = true) ∧
      t = findBranch s.rip b ∧
      Replay s.rip (continuation s) b (findBranchTrace s.rip) t ∧ t.mem = b.mem ∧
      Unchanged l (reader t) (reader s)

def RecordRun (d : Descriptor l) (r : ENRDecode.CheckedRecord) (w : LookupLoad l s) (u t : Cpu) (trace : EmitFound.X86_64.Transcript)
    (insertions : List CandidateInsert.X86_64.Access) : Prop :=
    let start := (sendEmit l s.rip u)
    EmitFound.X86_64.Entry w.emitGrant l.actions.size start ∧
    ∃ b, Replay s.rip (continuation s) u (emitTrace l s.rip) start ∧
      EmitFound.X86_64.Completed start b trace ∧
      trace.length ≤ 1000 ∧
      Buffered d s b r 87 ∧ InputsSame l (reader b) (reader u) ∧
      Encodes (EmitFound.X86_64.idBytes start) (decodedId r) ∧ EmitFound.X86_64.Result start b r.record ∧
      Action.X86_64.buffer start = l.actions.base ∧
      Action.X86_64.capacity start = l.actions.size ∧
      Action.X86_64.used start = usedAt l (reader s) ∧
      peerCount (reader b) l.lookup ≤ 16 ∧
      lookupAt (reader b) l.lookup = lookupAt (reader s) l.lookup ∧
      let n := (lookupAt (reader b) l.lookup).found
      let mid := counted l s.rip n b
      Replay s.rip (continuation s) b (countTrace l s.rip) mid ∧
        Buffered d s mid r 88 ∧ RowFrame l (reader mid) (reader b) ∧
        lookupAt (reader mid) l.lookup = {lookupAt (reader b) l.lookup with found := n+1#64} ∧
        let c := (sendInsert l s.rip mid)
        CandidateInsert.X86_64.Entry w.insertGrant c ∧
        Replay s.rip (continuation s) mid (insertTrace l s.rip) c ∧
          CandidateInsert.X86_64.Completed c t insertions ∧
          insertions.length ≤ 10000 ∧
          Buffered d s t r 92 ∧ DataSame l (reader c) (reader mid) ∧
          RowFrame l (reader t) (reader mid) ∧
          lookupAt (reader t) l.lookup = {lookupAt (reader c) l.lookup with
            active := (insertion (reader c) l.selfId.base l.lookup l.view.base).2}

/-- Control transfers and callee contracts up to the routing call. -/
inductive LookupRun (r : ENRDecode.CheckedRecord) (w : WriteLoad d s) (u : Cpu) : LookupHistory → Cpu → Prop where
  | absent (slot : l.lookupIndex = none)
      (next : Buffered d s (lookupBranch s.rip u) r 92) :
      LookupRun r w u .absent (lookupBranch s.rip u)
  | known {idx trace t} (slot : l.lookupIndex = some idx)
      (beginSearch : Buffered d s (lookupBranch s.rip u) r 80)
      (search : SearchRun (w.lookup idx slot) (lookupBranch s.rip u) t trace)
      (next : Buffered d s t r 92) (seen : seenAt l (reader t) = true) :
      LookupRun r w u (.known trace) t
  | fresh {idx trace z emitted inserted t} (slot : l.lookupIndex = some idx)
      (beginSearch : Buffered d s (lookupBranch s.rip u) r 80)
      (search : SearchRun (w.lookup idx slot) (lookupBranch s.rip u) z trace)
      (newPeer : Buffered d s z r 85) (unseen : seenAt l (reader z) = false)
      (recorded : RecordRun d r (w.lookup idx slot) z t emitted inserted) :
      LookupRun r w u (.fresh trace emitted inserted) t

def Selection (r : ENRDecode.CheckedRecord) (w : WriteLoad d s) (u : Cpu) (history : LookupHistory) (out : Cpu) : Prop :=
    let t := lookupBranch s.rip u
    Replay s.rip (continuation s) u (lookupBranchTrace s.rip) t ∧ t.mem = u.mem ∧
      Unchanged l (reader t) (reader s) ∧
      LookupRun r w u history out

end Discv5.NodesRecord.X86_64
