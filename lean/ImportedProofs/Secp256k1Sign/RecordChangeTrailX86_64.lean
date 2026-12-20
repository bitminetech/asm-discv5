import ImportedProofs.Secp256k1Sign.RecordChangeLastFrameX86_64
import ImportedProofs.Secp256k1Sign.RecordChangeAdvanceX86_64

namespace Discv5.RecordChange.X86_64

open Discv5.EntrySet.X86_64
open Discv5.RecordBuild (StateInput Input stateAt)
open Discv5.RecordBuild.Change
open Discv5.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (move_effect)
open Crypto.X86_64 (byteView)

set_option maxHeartbeats 4000000
set_option maxRecDepth 38000
attribute [local irreducible] toEntry toEndpoint

open Crypto.HMACSHA256.X86_64 (savedBase)


variable {s t v q y z : Cpu} {x : Input} {req : Request} {sk : Vector UInt8 32}
    {live : Address → Prop} {e : EntrySet.Entry} {g : Grants}

def Started (s t v : Cpu) (x : Input) (req : Request) (sk : Vector UInt8 32) :=
  AfterSave s t x req sk ∧ ∀ b ∈ prefixBlocks req.endpoint,
    Positioned (addresses s) (prefixState s t v req.endpoint b) b

theorem EntryRound.started {snapshot tr}
    (h : EntryRound g s t v x e sk snapshot tr)
    (a : EntryLoan g s x e sk live) (normal : canonical (s.rip + 96) = true) :
    Started s t v x (.entry e) sk := by
  have ret := h.returned
  refine ⟨h.start,prefix_positions a.save h.start ret a.fall normal⟩

theorem EndpointRound.started {snapshot tr}
    (h : EndpointRound g s t v x req sk snapshot tr)
    (a : EndpointLoan g s x req sk live) (normal : canonical (s.rip + 96) = true) :
    Started s t v x req sk := by
  have ret := h.returned
  have back : SetterReturn s.rip req.endpoint t v := by rw [a.endpoint];exact ret
  refine ⟨h.start,prefix_positions a.save h.start back a.fall normal⟩

def fullJourney (s t v z : Cpu) (ep : Bool) :=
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

end Discv5.RecordChange.X86_64
