import ImportedProofs.Discv5NodesRecord.RISCV64Forward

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

inductive FilterHistory where
  | port (endpoint : List ENREndpoint.RISCV64.Observation)
  | distance (endpoint : List ENREndpoint.RISCV64.Observation) (distance : List LogDistance.RISCV64.Access) (reads : List Address)
  | localId (endpoint : List ENREndpoint.RISCV64.Observation) (distance : List LogDistance.RISCV64.Access) (reads : List Address) (equal : List Model.ByteEqual.RISCV64.Observation)
  | accepted (endpoint : List ENREndpoint.RISCV64.Observation) (distance : List LogDistance.RISCV64.Access) (reads : List Address)
      (equal : List Model.ByteEqual.RISCV64.Observation) (rest : ForwardHistory)

def FilterHistory.nested : FilterHistory → Nat
  | .port ep => ep.length
  | .distance ep dist _ => ep.length + dist.length
  | .localId ep dist _ eq => ep.length + dist.length + eq.length
  | .accepted ep dist _ eq rest => ep.length + dist.length + eq.length + rest.nested

def FilterHistory.tail : FilterHistory → Option ForwardHistory
  | .accepted _ _ _ _ rest => some rest
  | _ => none

def PortVisit (d : Descriptor l) (r : ENRDecode.CheckedRecord) (_g : AdmitLoad l p base s)
    (u t : Machine) (trace : List ENREndpoint.RISCV64.Observation) : Prop :=
    ENREndpoint.RISCV64.Entry (endpointPlacement p u) u ∧
    ∃ b, ENREndpoint.RISCV64.Completed u b trace ∧ trace.length ≤ 32 ∧
      EndpointResume d p base s b r ∧ Unchanged l (reader p b) (reader p s) ∧
      BodyReplay base (link s) b (gateTrace l base r) t

def DistanceVisit (d : Descriptor l) (r : ENRDecode.CheckedRecord) (q : Request) (_g : AdmitLoad l p base s)
    (u t : Machine) (trace : List LogDistance.RISCV64.Access) (reads : List Address) : Prop :=
    let c := sendDistance l base u
    LogDistance.RISCV64.Entry (view p c) c (childPC base .distance) ∧
    ∃ b, BodyReplay base (link s) u (distanceTrace base) c ∧
      LogDistance.RISCV64.Completed (childPC base .distance) c b trace ∧ trace.length ≤ 315 ∧
      Checkpoint d p base s b r 80 ∧ b.mem = c.mem ∧ Unchanged l (reader p b) (reader p s) ∧
        let tr := scanStartTrace base l.request.base ++
          scanTrace base reads (requested q (decodedId r))
        tr.length ≤ 21 ∧
        (∀ a ∈ reads, OnAddNode.Inside (⟨a,2⟩ : Region) l.request ∧ a.toNat % 2 = 0) ∧
        BodyReplay base (link s) b tr t

def SelfVisit (d : Descriptor l) (r : ENRDecode.CheckedRecord) (_g : AdmitLoad l p base s)
    (u t : Machine) (trace : List Model.ByteEqual.RISCV64.Observation) : Prop :=
    let c := sendEqual l base u
    Requirements.ByteEqual.RISCV64.Entry (view p c) c ∧
    ∃ b, BodyReplay base (link s) u (equalTrace l base) c ∧
      Requirements.ByteEqual.RISCV64.Completed c b trace ∧ trace.length = 292 ∧
      Checkpoint d p base s b r 95 ∧ b.mem = c.mem ∧ Unchanged l (reader p b) (reader p s) ∧
      BodyReplay base (link s) b (selfTrace base) t

def FilterExit (d : Descriptor l) (p : Placement) (base : Address) (s : Machine)
    (q : Request) (r : ENRDecode.CheckedRecord) (u t : Machine) : Prop :=
  Checkpoint d p base s u r 133 ∧ Unchanged l (reader p u) (reader p s) ∧
  Bypass (inputAt l (reader p s) q) r ∧ BodyReplay base (link s) u (exitTrace s base) t

variable {g : AdmitLoad l p base s} {w : WriteLoad d p base s}

inductive FilterRun (r : ENRDecode.CheckedRecord) (q : Request) (g : AdmitLoad l p base s)
    (w : WriteLoad d p base s) (u : Machine) : FilterHistory → Machine → Prop where
  | port {b t ep} (gate : PortVisit d r g u b ep)
      (exit : FilterExit d p base s q r b t)
      (choice : ¬HasEndpoint r) :
      FilterRun r q g w u (.port ep) t
  | distance {b c t ep dist reads} (gate : PortVisit d r g u b ep)
      (scan : DistanceVisit d r q g b c dist reads)
      (exit : FilterExit d p base s q r c t)
      (choice : HasEndpoint r ∧ requested q (decodedId r) = false ∧ reads = distanceReads l q r) :
      FilterRun r q g w u (.distance ep dist reads) t
  | localId {b c z t ep dist reads eq} (gate : PortVisit d r g u b ep)
      (scan : DistanceVisit d r q g b c dist reads) (check : SelfVisit d r g c z eq)
      (exit : FilterExit d p base s q r z t)
      (choice : HasEndpoint r ∧ requested q (decodedId r) = true ∧
        decodedId r = (inputAt l (reader p s) q).table.localId ∧ reads = distanceReads l q r) :
      FilterRun r q g w u (.localId ep dist reads eq) t
  | accepted {b c z t ep dist reads eq rest} (gate : PortVisit d r g u b ep)
      (scan : DistanceVisit d r q g b c dist reads) (check : SelfVisit d r g c z eq)
      (next : Checkpoint d p base s z r 96) (same : Unchanged l (reader p z) (reader p s))
      (forward : Forward (inputAt l (reader p s) q) r)
      (retired : ForwardRun r w z rest t)
      (choice : reads = distanceReads l q r) :
      FilterRun r q g w u (.accepted ep dist reads eq rest) t

theorem FilterExit.correct (exit : FilterExit d p base s q r u t) (e : FrontLoad d p base s linked) :
    Dropped l p s t q := by
  obtain ⟨next,same,bad,path⟩ := exit
  obtain ⟨z,last,restore,mem⟩ := next.leave e.header e.returnSite
  rw [fixed_steps path last rfl]
  exact next.retained.drop e.header mem restore same (Descriptor.bypassed next.ok bad)

theorem Checkpoint.filter_exit (next : Checkpoint d p base s u r 133)
    (e : FrontLoad d p base s linked) (same : Unchanged l (reader p u) (reader p s))
    (bad : Bypass (inputAt l (reader p s) q) r) :
    ∃ t, FilterExit d p base s q r u t := by
  obtain ⟨t,tail,_⟩ := next.leave e.header e.returnSite
  exact ⟨t,next,same,bad,tail⟩

end Discv5.NodesRecord.RISCV64
