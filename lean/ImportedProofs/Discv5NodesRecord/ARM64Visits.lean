import ImportedProofs.Discv5NodesRecord.ARM64Forward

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

inductive FilterHistory where
  | port (endpoint : List ENREndpoint.ARM64.Observation)
  | distance (endpoint : List ENREndpoint.ARM64.Observation) (distance : List LogDistance.ARM64.Access) (reads : List Address)
  | localId (endpoint : List ENREndpoint.ARM64.Observation) (distance : List LogDistance.ARM64.Access) (reads : List Address) (equal : List Model.ByteEqual.ARM64.Observation)
  | accepted (endpoint : List ENREndpoint.ARM64.Observation) (distance : List LogDistance.ARM64.Access) (reads : List Address)
      (equal : List Model.ByteEqual.ARM64.Observation) (rest : ForwardHistory)

def FilterHistory.nested : FilterHistory → Nat
  | .port ep => ep.length
  | .distance ep dist _ => ep.length + dist.length
  | .localId ep dist _ eq => ep.length + dist.length + eq.length
  | .accepted ep dist _ eq rest => ep.length + dist.length + eq.length + rest.nested

def FilterHistory.tail : FilterHistory → Option ForwardHistory
  | .accepted _ _ _ _ rest => some rest
  | _ => none

def PortVisit (d : Descriptor l) (r : ENRDecode.CheckedRecord) (_g : AdmitLoad l s)
    (u t : State) (trace : List ENREndpoint.ARM64.Observation) : Prop :=
    ENREndpoint.ARM64.Entry u ∧
    ∃ b, ENREndpoint.ARM64.Completed u b trace ∧ trace.length ≤ 23 ∧
      EndpointResume d s b r ∧ Unchanged l (reader b) (reader s) ∧
      Replay s.pc (continuation s) b (gateTrace l s.pc r) t

def DistanceVisit (d : Descriptor l) (r : ENRDecode.CheckedRecord) (q : Request) (_g : AdmitLoad l s)
    (u t : State) (trace : List LogDistance.ARM64.Access) (reads : List Address) : Prop :=
    let c := sendDistance l s.pc u
    LogDistance.ARM64.Entry c ∧
    ∃ b, Replay s.pc (continuation s) u (distanceTrace s.pc) c ∧
      LogDistance.ARM64.Completed c b trace ∧ trace.length ≤ 40 ∧
      Checkpoint d s b r 65 ∧ b.mem = c.mem ∧ Unchanged l (reader b) (reader s) ∧
        let tr := scanStartTrace s.pc l.request.base ++
          scanTrace s.pc reads (requested q (decodedId r))
        tr.length ≤ 21 ∧
        (∀ a ∈ reads, OnAddNode.Inside (⟨a,2⟩ : Region) l.request ∧ a.toNat % 2 = 0) ∧
        Replay s.pc (continuation s) b tr t

def SelfVisit (d : Descriptor l) (r : ENRDecode.CheckedRecord) (_g : AdmitLoad l s)
    (u t : State) (trace : List Model.ByteEqual.ARM64.Observation) : Prop :=
    let c := sendEqual l s.pc u
    Requirements.ByteEqual.ARM64.Entry c ∧
    ∃ b, Replay s.pc (continuation s) u (equalTrace l s.pc) c ∧
      Requirements.ByteEqual.ARM64.Completed c b trace ∧ trace.length = 229 ∧
      Checkpoint d s b r 79 ∧ b.mem = c.mem ∧ Unchanged l (reader b) (reader s) ∧
      Replay s.pc (continuation s) b (selfTrace s.pc) t

def FilterExit (d : Descriptor l) (s : State)
    (q : Request) (r : ENRDecode.CheckedRecord) (u t : State) : Prop :=
  Checkpoint d s u r 112 ∧ Unchanged l (reader u) (reader s) ∧
  Bypass (inputAt l (reader s) q) r ∧ Replay s.pc (continuation s) u (finishTrace s) t

variable {g : AdmitLoad l s} {w : WriteLoad d s}

inductive FilterRun (r : ENRDecode.CheckedRecord) (q : Request) (g : AdmitLoad l s)
    (w : WriteLoad d s) (u : State) : FilterHistory → State → Prop where
  | port {b t ep} (gate : PortVisit d r g u b ep)
      (exit : FilterExit d s q r b t)
      (choice : ¬HasEndpoint r) :
      FilterRun r q g w u (.port ep) t
  | distance {b c t ep dist reads} (gate : PortVisit d r g u b ep)
      (scan : DistanceVisit d r q g b c dist reads)
      (exit : FilterExit d s q r c t)
      (choice : HasEndpoint r ∧ requested q (decodedId r) = false ∧ reads = distanceReads l q r) :
      FilterRun r q g w u (.distance ep dist reads) t
  | localId {b c z t ep dist reads eq} (gate : PortVisit d r g u b ep)
      (scan : DistanceVisit d r q g b c dist reads) (check : SelfVisit d r g c z eq)
      (exit : FilterExit d s q r z t)
      (choice : HasEndpoint r ∧ requested q (decodedId r) = true ∧
        decodedId r = (inputAt l (reader s) q).table.localId ∧ reads = distanceReads l q r) :
      FilterRun r q g w u (.localId ep dist reads eq) t
  | accepted {b c z t ep dist reads eq rest} (gate : PortVisit d r g u b ep)
      (scan : DistanceVisit d r q g b c dist reads) (check : SelfVisit d r g c z eq)
      (next : Checkpoint d s z r 80) (same : Unchanged l (reader z) (reader s))
      (forward : Forward (inputAt l (reader s) q) r)
      (retired : ForwardRun r w z rest t)
      (choice : reads = distanceReads l q r) :
      FilterRun r q g w u (.accepted ep dist reads eq rest) t

theorem FilterExit.correct (exit : FilterExit d s q r u t) (e : FrontLoad d s images) :
    Dropped l s t q := by
  obtain ⟨next,same,bad,path⟩ := exit
  obtain ⟨z,last,restore,mem⟩ := next.leave e.valid e.header e.returnSite
  rw [fixed_steps path last rfl]
  exact next.retained.drop e.valid e.header mem restore same (Descriptor.bypassed next.ok bad)

theorem Checkpoint.filter_exit (next : Checkpoint d s u r 112)
    (e : FrontLoad d s images) (same : Unchanged l (reader u) (reader s))
    (bad : Bypass (inputAt l (reader s) q) r) :
    ∃ t, FilterExit d s q r u t := by
  obtain ⟨t,tail,_⟩ := next.leave e.valid e.header e.returnSite
  exact ⟨t,next,same,bad,tail⟩

end Discv5.NodesRecord.ARM64
