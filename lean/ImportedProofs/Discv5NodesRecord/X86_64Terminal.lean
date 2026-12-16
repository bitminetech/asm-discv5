import ImportedProofs.Discv5NodesRecord.X86_64Settled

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

open Discv5.OnAddNode.X86_64 (NodeResult)

theorem fixed_steps {base stop : Address} {s t u : Cpu} {xs ys : List Access}
    (first : Replay base stop s xs t) (second : Replay base stop s ys u)
    (count : xs.length = ys.length) : t = u := by
  induction first generalizing u ys with
  | done => cases second <;> first | rfl | cases count
  | next _ _ fetch _ ih =>
    cases second with
    | done => cases count
    | next _ _ fetch' tail =>
      cases Option.some.inj (fetch.symm.trans fetch')
      exact ih tail (Nat.succ.inj count)

variable {w : WriteLoad d s} {history : LookupHistory} {events : List NodeAdd.X86_64.Access}

/-- The final call is described by its actual entry, completed child
    and epilogue. It carries no routing decision or caller postcondition. -/
def Terminal (r : ENRDecode.CheckedRecord) (w : WriteLoad d s) (u : Cpu)
    (events : List NodeAdd.X86_64.Access) (t : Cpu) : Prop :=
    let b := (sendAdd l s.rip u)
    Replay s.rip (continuation s) u (addTrace l s.rip) b ∧
    NodeAdd.X86_64.Entry w.nodeGrant b r.record ∧
    ∃ z, NodeAdd.X86_64.Completed b z events ∧
      Replay s.rip (continuation s) z (finishTrace s) t

structure Routed {l : Layout} (d : Descriptor l) (s : Cpu)
    (r : ENRDecode.CheckedRecord) (q : Request) (history : LookupHistory) (u : Cpu)
    (events : List NodeAdd.X86_64.Access) (t : Cpu) : Prop where
  restored : Restored s t
  outer : Outer l s t
  authenticated : OnAddNode.selected decompressKey verifySignature d.wire = some r
  routing : let b := sendAdd l s.rip u
    ∃ z, NodeAdd.X86_64.Completed b z events ∧ t.mem = z.mem ∧
      NodeResult b z r.record (reference decompressKey verifySignature (inputAt l (reader s) q) l.descriptor).routing
  result : ∃ action, Outcome authenticated (reader s) q (reader t) action ∧
    Receipt l s r history t action
  limit : ∀ idx, l.lookupIndex = some idx → peerCount (reader t) l.lookup ≤ 16
  bound : events.length ≤ Target.x86_64.nodeSteps

theorem Terminal.unique {t' : Cpu} {events' : List NodeAdd.X86_64.Access}
    (first : Terminal r w u events t) (second : Terminal r w u events' t') :
    t = t' ∧ events = events' := by
  unfold Terminal at first second
  generalize sendAdd l s.rip u = b at first second
  obtain ⟨_,_,_,actual,final⟩ := first
  obtain ⟨_,_,_,child,restore⟩ := second
  obtain ⟨rfl,rfl⟩ := NodeAdd.X86_64.Replay.completed_unique actual.1 child.1 actual.2 child.2
  exact ⟨fixed_steps final restore rfl,rfl⟩

set_option maxHeartbeats 3500000 in
theorem Settled.terminate (settled : Settled d s r q history u)
    (e : FrontLoad d s mode) (w : WriteLoad d s)
    (init : Initial l (reader s) q) (forward : Forward (inputAt l (reader s) q) r) :
    ∃ events t, Terminal r w u events t ∧ Routed d s r q history u events t := by
  obtain ⟨action,outcome,receipt⟩ := settled.result
  have run := settled.next.commit e.valid e.header e.returnSite w.text init forward settled.frame
    outcome w.route
  obtain ⟨path,_,entry,z,events,t,done,bound,routing,tail,restored,mem,keep,_,latest,queue,limit⟩ := run
  exact ⟨events,t,⟨path,entry,z,done,tail⟩,restored,
    (by intro a out apart; rw [mem]; exact keep.external e.valid e.header a out apart),
    settled.next.ok,⟨z,done,mem,routing⟩,⟨action,latest,receipt.transfer queue⟩,
    limit,bound⟩

theorem Terminal.correct (exec : Terminal r w u events t)
    (settled : Settled d s r q history u) (e : FrontLoad d s mode)
    (init : Initial l (reader s) q) (forward : Forward (inputAt l (reader s) q) r) :
    Routed d s r q history u events t := by
  obtain ⟨_,_,path,result⟩ := settled.terminate e w init forward
  obtain ⟨rfl,rfl⟩ := exec.unique path
  exact result

end Discv5.NodesRecord.X86_64
