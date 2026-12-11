import ImportedProofs.Discv5SendWhoareyouARM64.PrefixSchedule
import ImportedProofs.Discv5SendWhoareyouARM64.PublicInputs
import ImportedProofs.Discv5SendWhoareyouARM64.Effects

namespace Discv5.SendWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.AES128CTR.ARM64 Crypto.Baseline

def publicCost (scalar : InstructionObservation → Nat) (copy : Discv5.Copy.ARM64.Observation → Nat)
    (queue : Discv5.SendPacket.ARM64.Transcript → Nat) (trace : Transcript) : Nat :=
  (trace.wrapper.map scalar).sum + (trace.aes.map scalar).sum +
    (trace.headerCopy.map copy).sum + (trace.ivCopy.map copy).sum + (trace.packetCopy.map copy).sum +
    queue trace.send

def disclosureFrame (s t : State) (challenge : Challenge) : Prop :=
  ∀ p, OutsideLocals s p →
    (∀ record, reference (Discv5.Action.ARM64.capacity s) (Discv5.Action.ARM64.used s) challenge = some record →
      ¬ (actionRecord s).Contains p ∧ ¬ (actionCount s).Contains p) →
    t.mem.cells p = s.mem.cells p

def ScheduledPublication (s t : State) (challenge : Challenge) : Prop :=
  ∀ record, reference (Discv5.Action.ARM64.capacity s) (Discv5.Action.ARM64.used s) challenge = some record →
    Published s record t

def requirements : Discv5.Baseline.Requirements where
  image := Discv5.Baseline.arm64Image (words objectCalls)
  reference := ∀ s t copy ctr send calls challenge actual trace,
    Entry s copy ctr send calls challenge actual → Serial s t copy ctr send calls trace →
    Result s t challenge
  abi := ∀ s t copy ctr send calls challenge actual trace,
    Entry s copy ctr send calls challenge actual → Serial s t copy ctr send calls trace →
    SavedABI s t ∧ RegisterFrame platformReserved s t
  memorySafety := ∀ s t copy ctr send calls challenge actual trace,
    Entry s copy ctr send calls challenge actual → Serial s t copy ctr send calls trace →
    (∀ p, t.mem.perm p = s.mem.perm p) ∧
    ∀ (env : BorrowEnvironment (scope s copy ctr send calls) (fun _ => True)) out events,
      Interleaved (LinkedImages s copy ctr send calls) env 0 s events out →
      ∀ event ∈ events, CallAccess (scope s copy ctr send calls) (observedAccessEvent event)
  termination := ∀ s copy ctr send calls challenge actual,
    Entry s copy ctr send calls challenge actual →
    ∃ t trace, Serial s t copy ctr send calls trace ∧ trace.length ≤ stepBound ∧
      ∀ u other, Serial s u copy ctr send calls other → u = t ∧ other = trace
  concurrency := ∀ s t copy ctr send calls challenge actual trace,
    Entry s copy ctr send calls challenge actual → Serial s t copy ctr send calls trace →
    ∀ env : BorrowEnvironment (scope s copy ctr send calls) (fun _ => True), ∃ out events,
      Interleaved (LinkedImages s copy ctr send calls) env 0 s events out ∧ trace.length = events.length ∧
      CPUProjection t = CPUProjection out ∧
      SameCellsOn (scope s copy ctr send calls).protected t.mem out.mem ∧
      ScheduledPublication s out challenge ∧
      (∀ other otherEvents, Interleaved (LinkedImages s copy ctr send calls) env 0 s otherEvents other →
        events.length = otherEvents.length → events = otherEvents ∧ out = other)
  publicTrace := ∀ s t u v copy ctr send calls left right actual a b,
    Entry s copy ctr send calls left actual → Entry t copy ctr send calls right actual → SamePublic s t →
    Serial s u copy ctr send calls a → Serial t v copy ctr send calls b → a = b
  disclosure := ∀ s t copy ctr send calls challenge actual trace,
    Entry s copy ctr send calls challenge actual → Serial s t copy ctr send calls trace → disclosureFrame s t challenge
  timing := ∀ scalar copyCost queue s t u v copy ctr send calls left right actual a b,
    Entry s copy ctr send calls left actual → Entry t copy ctr send calls right actual → SamePublic s t →
    Serial s u copy ctr send calls a → Serial t v copy ctr send calls b →
    publicCost scalar copyCost queue a = publicCost scalar copyCost queue b
  effects := ∀ s t copy ctr send calls challenge actual trace,
    Entry s copy ctr send calls challenge actual → Serial s t copy ctr send calls trace → PreservesEffects s t

end Discv5.SendWhoareyou.ARM64
