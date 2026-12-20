import ImportedProofs.Secp256k1Sign.RecordChangeLastFrameRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeAdvanceRISCV64

namespace Discv5.RecordChange.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild (Input StateInput stateAt)
open Discv5.RecordBuild.Change
open Discv5.EntrySet.RISCV64
open Discv5.Bucket.RISCV64 (Placement savedGpr view)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)

set_option maxHeartbeats 4200000
set_option maxRecDepth 36000
attribute [local irreducible] toEndpoint toEntry

open Discv5.Baseline (Address)



variable {s t v q y z : CPU} {x : Input} {req : Request} {sk : Vector UInt8 32}
    {live : Address → Prop} {e : EntrySet.Entry} {p : Placement} {layout : TranslatedMemory} {k out : RegisterMachine}

def Started (s t v : CPU) (x : Input) (req : Request) (sk : Vector UInt8 32) :=
  AfterSave s t x req sk ∧ ∀ b ∈ prefixBlocks req.endpoint,
    Positioned (addresses s) (prefixState s t v req.endpoint b) b

theorem EntryRound.started {rc tr}
    (h : EntryRound p s t k out x e sk rc tr)
    (one : VirtualState layout k (toEntry s.pc t)) (two : VirtualState layout out v) :
    Started s t v x (.entry e) sk := by
  have ret := (h.returned one two).1
  refine ⟨h.start,prefix_positions h.start ret⟩

theorem EndpointRound.started {rc tr}
    (h : EndpointRound p s t k out x req sk rc tr)
    (endpoint : req.endpoint = true)
    (one : VirtualState layout k (toEndpoint s.pc t)) (two : VirtualState layout out v) :
    Started s t v x req sk := by
  have ret := (h.returned endpoint one two).1
  have back : SetterReturn s.pc req.endpoint t v := by rw [endpoint];exact ret
  refine ⟨h.start,prefix_positions h.start back⟩

def fullJourney (s t v z : CPU) (ep : Bool) :=
  journey s t v s (afterSetter ep v) s z ep

theorem Started.full_path (h : Started s t v x req sk) (bad : full x req.writes = true)
    (failure : Recovery.Failed s (afterSetter req.endpoint v) x req sk)
    (last : Positioned (addresses s) z .exit) :
    (fullJourney s t v z req.endpoint).Valid (Positioned (addresses s)) req.endpoint (route x req sk) := by
  rw [route,if_pos bad]
  refine ⟨h.2,fun hn => (hn rfl).elim,fun he => ?_,fun _ => failure.positions,fun he => ?_,last⟩ <;>
    contradiction

theorem Started.failed_path (h : Started s t v x req sk) (failed : route x req sk = .failed)
    (sign : ∀ b ∈ signingBlocks, Positioned (addresses s) (signs (afterSetter req.endpoint v) q b) b)
    (undo : Positioned (addresses s) (checked q) .decrement)
    (failure : Recovery.Failed s y x req sk) (last : Positioned (addresses s) z .exit) :
    (journey s t v q y s z req.endpoint).Valid (Positioned (addresses s)) req.endpoint (route x req sk) := by
  rw [failed]
  exact ⟨h.2,fun _ => sign,fun _ => undo,fun _ => failure.positions,fun he => by contradiction,last⟩

theorem Started.published_path (h : Started s t v x req sk) (ok : route x req sk = .published)
    (sign : ∀ b ∈ signingBlocks, Positioned (addresses s) (signs (afterSetter req.endpoint v) q b) b)
    (publish : ∀ b ∈ publishBlocks, Positioned (addresses s) (emitState q y b) b)
    (last : Positioned (addresses s) z .exit) :
    (journey s t v q s y z req.endpoint).Valid (Positioned (addresses s)) req.endpoint (route x req sk) := by
  rw [ok]
  exact ⟨h.2,fun _ => sign,fun he => by contradiction,fun hn => (hn rfl).elim,fun _ => publish,last⟩

end Discv5.RecordChange.RISCV64
