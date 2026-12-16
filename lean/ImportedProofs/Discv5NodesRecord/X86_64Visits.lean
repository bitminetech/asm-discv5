import ImportedProofs.Discv5NodesRecord.X86_64Forward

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

inductive FilterHistory where
  | port (endpoint : List ENREndpoint.X86_64.Observation)
  | distance (endpoint : List ENREndpoint.X86_64.Observation) (distance : List LogDistance.X86_64.Access) (reads : List Address)
  | localId (endpoint : List ENREndpoint.X86_64.Observation) (distance : List LogDistance.X86_64.Access) (reads : List Address) (equal : List (Fin 14))
  | accepted (endpoint : List ENREndpoint.X86_64.Observation) (distance : List LogDistance.X86_64.Access) (reads : List Address)
      (equal : List (Fin 14)) (rest : ForwardHistory)

def FilterHistory.nested : FilterHistory → Nat
  | .port ep => ep.length
  | .distance ep dist _ => ep.length + dist.length
  | .localId ep dist _ eq => ep.length + dist.length + eq.length
  | .accepted ep dist _ eq rest => ep.length + dist.length + eq.length + rest.nested

def FilterHistory.tail : FilterHistory → Option ForwardHistory
  | .accepted _ _ _ _ rest => some rest
  | _ => none

def PortVisit (d : Descriptor l) (r : ENRDecode.CheckedRecord) (g : AdmitLoad l s)
    (u t : Cpu) (trace : List ENREndpoint.X86_64.Observation) : Prop :=
    ENREndpoint.X86_64.Entry g.endpointGrant u ∧
    ∃ b, ENREndpoint.X86_64.Completed u b trace ∧ trace.length ≤ 32 ∧
      EndpointResume d s b r ∧ Unchanged l (reader b) (reader s) ∧
      Replay s.rip (continuation s) b (gateTrace l s.rip r) t

def DistanceVisit (d : Descriptor l) (r : ENRDecode.CheckedRecord) (q : Request) (g : AdmitLoad l s)
    (u t : Cpu) (trace : List LogDistance.X86_64.Access) (reads : List Address) : Prop :=
    let c := sendDistance l s.rip u
    LogDistance.X86_64.Entry g.distanceGrant c ∧
    ∃ b, Replay s.rip (continuation s) u (distanceTrace l s.rip) c ∧
      LogDistance.X86_64.Completed c b trace ∧ trace.length ≤ 40 ∧
      Checkpoint d s b r 52 ∧ b.mem = c.mem ∧ Unchanged l (reader b) (reader s) ∧
        let tr := scanStartTrace s.rip l.request.base ++
          scanTrace s.rip reads (requested q (decodedId r))
        tr.length ≤ 28 ∧
        (∀ a ∈ reads, OnAddNode.Inside (⟨a,2⟩ : Region) l.request ∧ a.toNat % 2 = 0) ∧
        Replay s.rip (continuation s) b tr t

def SelfVisit (d : Descriptor l) (r : ENRDecode.CheckedRecord) (g : AdmitLoad l s)
    (u t : Cpu) (trace : List (Fin 14)) : Prop :=
    let c := sendEqual l s.rip u
    Requirements.ByteEqual.X86_64.Entry g.selfGrant c ∧
    ∃ b, Replay s.rip (continuation s) u (equalTrace l s.rip) c ∧
      Requirements.ByteEqual.X86_64.Completed c b trace ∧ trace.length = 295 ∧
      Checkpoint d s b r 67 ∧ b.mem = c.mem ∧ Unchanged l (reader b) (reader s) ∧
      Replay s.rip (continuation s) b (selfTrace s.rip) t

def FilterExit (d : Descriptor l) (s : Cpu)
    (q : Request) (r : ENRDecode.CheckedRecord) (u t : Cpu) : Prop :=
  Checkpoint d s u r 96 ∧ Unchanged l (reader u) (reader s) ∧
  Bypass (inputAt l (reader s) q) r ∧ Replay s.rip (continuation s) u (finishTrace s) t

variable {g : AdmitLoad l s} {w : WriteLoad d s}

inductive FilterRun (r : ENRDecode.CheckedRecord) (q : Request) (g : AdmitLoad l s)
    (w : WriteLoad d s) (u : Cpu) : FilterHistory → Cpu → Prop where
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
      (next : Checkpoint d s z r 69) (same : Unchanged l (reader z) (reader s))
      (forward : Forward (inputAt l (reader s) q) r)
      (retired : ForwardRun r w z rest t)
      (choice : reads = distanceReads l q r) :
      FilterRun r q g w u (.accepted ep dist reads eq rest) t

theorem FilterExit.correct (exit : FilterExit d s q r u t) (e : FrontLoad d s mode) :
    Dropped l s t q := by
  obtain ⟨next,same,bad,path⟩ := exit
  obtain ⟨z,last,restore,mem⟩ := next.leave e.valid e.header e.returnSite
  rw [fixed_steps path last rfl]
  exact next.retained.drop e.valid e.header mem restore same (Descriptor.bypassed next.ok bad)

theorem Checkpoint.filter_exit (next : Checkpoint d s u r 96)
    (e : FrontLoad d s mode) (same : Unchanged l (reader u) (reader s))
    (bad : Bypass (inputAt l (reader s) q) r) :
    ∃ t, FilterExit d s q r u t := by
  obtain ⟨t,tail,_⟩ := next.leave e.valid e.header e.returnSite
  exact ⟨t,next,same,bad,tail⟩

end Discv5.NodesRecord.X86_64
