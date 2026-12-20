import ImportedProofs.Secp256k1Sign.RecordChangeLastFrameARM64
import ImportedProofs.Secp256k1Sign.RecordChangeAdvanceARM64

namespace Discv5.RecordChange.ARM64

open Discv5.EntrySet.ARM64
open Discv5.RecordBuild (StateInput Input stateAt)
open Discv5.RecordBuild.Change
open Discv5.Baseline (Address)
open Arm64

set_option maxHeartbeats 4000000
set_option maxRecDepth 38000
attribute [local irreducible] toEntry toEndpoint



variable {s t v q y z : State} {x : Input} {req : Request} {sk : Vector UInt8 32}
    {live : Address → Prop} {e : EntrySet.Entry}

def Started (s t v : State) (x : Input) (req : Request) (sk : Vector UInt8 32) :=
  AfterSave s t x req sk ∧ ∀ b ∈ prefixBlocks req.endpoint,
    Positioned (addresses s) x req sk (prefixState s t v req.endpoint b) b

theorem EntryRound.started {snapshot tr}
    (h : EntryRound s t v x e sk snapshot tr)
    (a : EntryLoan s x e sk live) :
    Started s t v x (.entry e) sk := by
  have ret := h.returned
  refine ⟨h.start,prefix_positions a.save h.start ret ?_ ?_ h.decision.status⟩
  · rw [h.start.regs.2.2.2.1]
    exact (a.start h.save).2.canRead a.read
  · intro no
    rw [h.start.regs.2.2.2.1]
    have r := (a.start h.save).2
    exact ⟨r.canRead a.key,r.canRead a.value⟩

theorem EndpointRound.started {snapshot tr}
    (h : EndpointRound s t v x req sk snapshot tr)
    (a : EndpointLoan s x req sk live) :
    Started s t v x req sk := by
  have ret := h.returned
  have back : SetterReturn s.pc req.endpoint t v := by rw [a.endpoint];exact ret
  refine ⟨h.start,prefix_positions a.save h.start back ?_ ?_ h.decision.status⟩
  · rw [h.start.regs.2.2.2.1]
    exact (a.start h.save).2.canRead a.read
  · intro no
    rw [a.endpoint] at no; contradiction

def fullJourney (s t v z : State) (ep : Bool) :=
  journey s t v s (afterSetter ep v) s z ep

theorem Started.full_path (h : Started s t v x req sk) (bad : full x req.writes = true)
    (failure : Recovery.Failed s (afterSetter req.endpoint v) x req sk)
    (last : Positioned (addresses s) x req sk z .exit) :
    (fullJourney s t v z req.endpoint).Valid (Positioned (addresses s) x req sk) req.endpoint (route x req sk) := by
  rw [route,if_pos bad]
  refine ⟨h.2,fun hn => (hn rfl).elim,fun he => ?_,fun _ => failure.positions,fun he => ?_,last⟩ <;>
    contradiction

theorem Started.failed_path (h : Started s t v x req sk) (failed : route x req sk = .failed)
    (sign : ∀ b ∈ signingBlocks, Positioned (addresses s) x req sk (signs (afterSetter req.endpoint v) q b) b)
    (undo : Positioned (addresses s) x req sk (checked q) .decrement)
    (failure : Recovery.Failed s y x req sk) (last : Positioned (addresses s) x req sk z .exit) :
    (journey s t v q y s z req.endpoint).Valid (Positioned (addresses s) x req sk) req.endpoint (route x req sk) := by
  rw [failed]
  exact ⟨h.2,fun _ => sign,fun _ => undo,fun _ => failure.positions,fun he => by contradiction,last⟩

theorem Started.published_path (h : Started s t v x req sk) (ok : route x req sk = .published)
    (sign : ∀ b ∈ signingBlocks, Positioned (addresses s) x req sk (signs (afterSetter req.endpoint v) q b) b)
    (publish : ∀ b ∈ publishBlocks, Positioned (addresses s) x req sk (emitState q y b) b)
    (last : Positioned (addresses s) x req sk z .exit) :
    (journey s t v q s y z req.endpoint).Valid (Positioned (addresses s) x req sk) req.endpoint (route x req sk) := by
  rw [ok]
  exact ⟨h.2,fun _ => sign,fun he => by contradiction,fun hn => (hn rfl).elim,fun _ => publish,last⟩

end Discv5.RecordChange.ARM64
