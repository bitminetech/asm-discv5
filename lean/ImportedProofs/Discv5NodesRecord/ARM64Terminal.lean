import ImportedProofs.Discv5NodesRecord.ARM64Settled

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

open Discv5.OnAddNode.ARM64 (NodeResult)

theorem fixed_steps {base stop : Address} {s t u : State} {xs ys : List Access}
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

variable {w : WriteLoad d s} {history : LookupHistory} {events : List NodeAdd.ARM64.Event}

/-- The final call is described by its actual entry, completed child
    and epilogue. It carries no routing decision or caller postcondition. -/
def Terminal (r : ENRDecode.CheckedRecord) (_w : WriteLoad d s) (u : State)
    (events : List NodeAdd.ARM64.Event) (t : State) : Prop :=
    let b := (sendAdd l s.pc u)
    Replay s.pc (continuation s) u (addTrace s.pc) b ∧
    NodeAdd.ARM64.Entry b r.record ∧
    ∃ z, NodeAdd.ARM64.Completed b z events ∧
      Replay s.pc (continuation s) z (finishTrace s) t

structure Routed {l : Layout} (d : Descriptor l) (s : State)
    (r : ENRDecode.CheckedRecord) (q : Request) (history : LookupHistory) (u : State)
    (events : List NodeAdd.ARM64.Event) (t : State) : Prop where
  restored : Restored s t
  outer : Outer l s t
  permissions : ∀ a, t.mem.perm a = s.mem.perm a
  authenticated : OnAddNode.selected decompressKey verifySignature d.wire = some r
  routing : let b := sendAdd l s.pc u
    ∃ z, NodeAdd.ARM64.Completed b z events ∧ t.mem = z.mem ∧
      NodeResult b z r.record (reference decompressKey verifySignature (inputAt l (reader s) q) l.descriptor).routing
  result : ∃ action, Outcome authenticated (reader s) q (reader t) action ∧
    Receipt l s r history t action
  limit : ∀ idx, l.lookupIndex = some idx → peerCount (reader t) l.lookup ≤ 16
  bound : events.length ≤ Target.arm64.nodeSteps

theorem Terminal.unique {t' : State} {events' : List NodeAdd.ARM64.Event}
    (first : Terminal r w u events t) (second : Terminal r w u events' t') :
    t = t' ∧ events = events' := by
  unfold Terminal at first second
  generalize sendAdd l s.pc u = b at first second
  obtain ⟨_,entry,_,actual,final⟩ := first
  obtain ⟨_,_,_,child,restore⟩ := second
  have children : NodeAdd.ARM64.CheckedChildren :=
    ⟨ARM64.discv5_enr_endpoint.equal, ARM64.discv5_equal.equal,
      ARM64.discv5_node_find.equal, ARM64.discv5_ip_fits.equal,
      ARM64.discv5_bucket.equal, ARM64.discv5_node_count.equal,
      ARM64.discv5_zero.equal, ARM64.discv5_copy.equal⟩
  obtain ⟨rfl,rfl⟩ := NodeAdd.ARM64.Replay.unique entry children actual.1 actual.2.1 child.1 child.2.1
  exact ⟨fixed_steps final restore rfl,rfl⟩

set_option maxHeartbeats 3500000 in
theorem Settled.terminate (settled : Settled d s r q history u)
    (e : FrontLoad d s images) (w : WriteLoad d s)
    (init : Initial l (reader s) q) (forward : Forward (inputAt l (reader s) q) r) :
    ∃ events t, Terminal r w u events t ∧ Routed d s r q history u events t := by
  obtain ⟨action,outcome,receipt⟩ := settled.result
  have run := settled.next.commit e.valid e.header e.returnSite w.text init forward settled.frame
    outcome w.route
  obtain ⟨path,_,entry,z,events,t,done,bound,routing,tail,restored,mem,keep,_,perm,latest,queue,limit⟩ := run
  exact ⟨events,t,⟨path,entry,z,done,tail⟩,restored,
    (by intro a out apart; rw [mem]; exact keep.external e.valid e.header a out apart),
    (by intro a; rw [mem,perm]),settled.next.ok,⟨z,done,mem,routing⟩,⟨action,latest,receipt.transfer queue⟩,
    limit,bound⟩

theorem Terminal.correct (exec : Terminal r w u events t)
    (settled : Settled d s r q history u) (e : FrontLoad d s images)
    (init : Initial l (reader s) q) (forward : Forward (inputAt l (reader s) q) r) :
    Routed d s r q history u events t := by
  obtain ⟨_,_,path,result⟩ := settled.terminate e w init forward
  obtain ⟨rfl,rfl⟩ := exec.unique path
  exact result

end Discv5.NodesRecord.ARM64
