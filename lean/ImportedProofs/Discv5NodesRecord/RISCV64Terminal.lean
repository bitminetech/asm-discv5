import ImportedProofs.Discv5NodesRecord.RISCV64Settled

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

open Discv5.OnAddNode.RISCV64 (NodeResult)

private theorem same_step {s t u : Machine} {x y : Discv5.LogDistance.RISCV64.Site}
    (xf : (LeanRV64D.Functions.fetch ()).run s = .ok x.encoding.fetchResult s)
    (xd : x.encoding.decode.run s = .ok x.instr s)
    (xr : (retireDecoded x.encoding.width x.instr).run s = .ok true t)
    (yf : (LeanRV64D.Functions.fetch ()).run s = .ok y.encoding.fetchResult s)
    (yd : y.encoding.decode.run s = .ok y.instr s)
    (yr : (retireDecoded y.encoding.width y.instr).run s = .ok true u) : t = u := by
  have encoded := (EStateM.Result.ok.inj (xf.symm.trans yf)).1
  have same : x.encoding = y.encoding := by
    generalize x.encoding = ex at encoded ⊢
    generalize y.encoding = ey at encoded ⊢
    cases ex <;> cases ey <;> simp_all [Discv5.LogDistance.RISCV64.Encoding.fetchResult]
  rw [same] at xd xr
  rw [(EStateM.Result.ok.inj (xd.symm.trans yd)).1] at xr
  exact (EStateM.Result.ok.inj (xr.symm.trans yr)).2

private theorem node_unique {base stop : Address} {s t u : Machine} {xs ys : List Access}
    (first : NodeAdd.RISCV64.Replay base stop s xs t) (second : NodeAdd.RISCV64.Replay base stop s ys u)
    (ret : t.regs.get? .PC = some stop) (ret' : u.regs.get? .PC = some stop) : t = u ∧ xs = ys := by
  induction first generalizing u ys with
  | done =>
    cases second with
    | done => exact ⟨rfl,rfl⟩
    | next running _ _ => exact False.elim (running ret)
  | next running step _ ih =>
    cases second with
    | done => exact False.elim (running ret')
    | next _ step' tail =>
      cases step.retired.deterministic step'.retired
      cases step.event_deterministic step'
      obtain ⟨rfl,rfl⟩ := ih tail ret ret'
      exact ⟨rfl,rfl⟩

theorem fixed_steps {base stop : Address} {s t u : Machine} {xs ys : List Access}
    (first : BodyReplay base stop s xs t) (second : BodyReplay base stop s ys u)
    (count : xs.length = ys.length) : t = u := by
  induction first generalizing u ys with
  | done => cases second <;> first | rfl | cases count
  | next site _ _ _ fetch decode retire _ ih =>
    cases second with
    | done => cases count
    | next other _ _ _ fetch' decode' retire' tail =>
      cases same_step (x := site) (y := other) fetch decode retire fetch' decode' retire'
      exact ih tail (Nat.succ.inj count)

variable {w : WriteLoad d p base s} {history : LookupHistory} {events : List Access}

/-- The final call is described by its actual entry, completed child
    and epilogue. It carries no routing decision or caller postcondition. -/
def Terminal (r : ENRDecode.CheckedRecord) (_w : WriteLoad d p base s) (u : Machine)
    (events : List Access) (t : Machine) : Prop :=
    let b := (sendAdd l base u)
    BodyReplay base (link s) u (addTrace base) b ∧
    NodeAdd.RISCV64.Entry p b (childPC base .addNode) r.record ∧
    ∃ z, NodeAdd.RISCV64.Completed (childPC base .addNode) b z events ∧
      BodyReplay base (link s) z (exitTrace s base) t

structure Routed {l : Layout} (d : Descriptor l) (p : Placement) (base : Address) (s : Machine)
    (r : ENRDecode.CheckedRecord) (q : Request) (history : LookupHistory) (u : Machine)
    (events : List Access) (t : Machine) : Prop where
  restored : Restored p s t
  outer : Outer l p s t
  authenticated : OnAddNode.selected decompressKey verifySignature d.wire = some r
  routing : let b := sendAdd l base u
    ∃ z, NodeAdd.RISCV64.Completed (childPC base .addNode) b z events ∧ t.mem = z.mem ∧
      NodeResult p b z r.record (reference decompressKey verifySignature (inputAt l (reader p s) q) l.descriptor).routing
  result : ∃ action, Outcome authenticated (reader p s) q (reader p t) action ∧
    Receipt l p base s r history t action
  limit : ∀ idx, l.lookupIndex = some idx → peerCount (reader p t) l.lookup ≤ 16
  bound : events.length ≤ Target.riscv64.nodeSteps

theorem Terminal.unique {t' : Machine} {events' : List Access}
    (first : Terminal r w u events t) (second : Terminal r w u events' t') :
    t = t' ∧ events = events' := by
  unfold Terminal at first second
  generalize sendAdd l base u = b at first second
  obtain ⟨_,_,_,actual,final⟩ := first
  obtain ⟨_,_,_,child,restore⟩ := second
  obtain ⟨rfl,rfl⟩ := node_unique actual.1 child.1 actual.2 child.2
  exact ⟨fixed_steps final restore rfl,rfl⟩

set_option maxHeartbeats 3500000 in
theorem Settled.terminate (settled : Settled d p base s r q history u)
    (e : FrontLoad d p base s linked) (w : WriteLoad d p base s)
    (init : Initial l (reader p s) q) (forward : Forward (inputAt l (reader p s) q) r) :
    ∃ events t, Terminal r w u events t ∧ Routed d p base s r q history u events t := by
  obtain ⟨action,outcome,receipt⟩ := settled.result
  have run := settled.next.commit e.valid e.header e.returnSite w.text init forward settled.frame
    outcome w.separate w.nodePC w.route
  obtain ⟨path,_,entry,z,events,t,done,bound,routing,tail,restored,mem,keep,_,latest,queue,limit⟩ := run
  exact ⟨events,t,⟨path,entry,z,done,tail⟩,restored,
    (by intro a out apart; rw [mem]; exact keep.external e.header a out apart),
    settled.next.ok,⟨z,done,mem,routing⟩,⟨action,latest,receipt.transfer queue⟩,
    limit,bound⟩

theorem Terminal.correct (exec : Terminal r w u events t)
    (settled : Settled d p base s r q history u) (e : FrontLoad d p base s linked)
    (init : Initial l (reader p s) q) (forward : Forward (inputAt l (reader p s) q) r) :
    Routed d p base s r q history u events t := by
  obtain ⟨_,_,path,result⟩ := settled.terminate e w init forward
  obtain ⟨rfl,rfl⟩ := exec.unique path
  exact result

end Discv5.NodesRecord.RISCV64
