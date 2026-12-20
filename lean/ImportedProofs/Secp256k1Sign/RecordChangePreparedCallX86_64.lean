import ImportedProofs.Secp256k1Sign.RecordChangeBuildSiteX86_64

import ImportedProofs.Secp256k1Sign.RecordChangeTrailX86_64

namespace Discv5.RecordChange.X86_64

open Discv5.RecordBuild
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.X86_64
open Discv5.Baseline (Address)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] RecordBuild.reference RecordBuild.signature Change.wire

variable {l : LinkLayout} {base : Address} {x : Input} {req : Request}
    {capacity used : Nat} {before saved : StateBytes}

open Crypto.Baseline (AccessEvent)
variable {parent : Address} {s : Cpu}


open Crypto.Poly1305.X86_64 (move move_effect)
open Discv5.IDVerify.X86_64.CallerABI (returnPC)

variable {t w : Cpu} {sk : Vector UInt8 32} {live keep : Address → Prop}
    {event : EntrySet.Entry} {g : EntrySet.X86_64.Grants}

structure PreparedCall (s t w : Cpu) (x : Input) (req : Request) (sk : Vector UInt8 32)
    (live keep : Address → Prop) : Prop where
  start : Started s t w x req sk
  progress : Progress s.rip req.endpoint t w x req sk (stateAt (byteView s.mem) (rootPtr s))
    (window t.mem.read (tmpPtr s))
  reach : Reached s (afterSetter req.endpoint w) (signingCall (afterSetter req.endpoint w)) x req sk
  site : BuildSite s (signingCall (afterSetter req.endpoint w)) live
  stable : Retained keep t.mem.read (signingCall (afterSetter req.endpoint w)).mem.read
  ordered : Ordered x
  valid : req.Valid

theorem Recovery.EntryFallback.prepare_call {snapshot tr}
    (a : Recovery.EntryFallback g s x event sk live keep)
    (run : EntryRound g s t w x event sk snapshot tr)
    (room : full x (Request.entry event).writes = false) :
    PreparedCall s t w x (.entry event) sk live keep := by
  have start := run.started a.openCall a.closeCall.normal
  have prog := run.launch a.openCall a.closeCall.normal a.closeCall.target a.closeCall.build
  obtain ⟨reach,retained⟩ := a.sign run room
  have prior := (a.openCall.start run.save).2
  have forward := Recovery.entry_forward run a.closeCall.normal a.closeCall.target
  have site := prog.build_site reach forward (prior.trans (retained.restrict a.closeCall.retained))
  exact ⟨start,prog,reach,site,retained,run.decision.ordered,run.decision.valid⟩

theorem Recovery.EndpointFallback.prepare_call {snapshot tr}
    (a : Recovery.EndpointFallback g s x req sk live keep)
    (run : EndpointRound g s t w x req sk snapshot tr)
    (room : full x req.writes = false) :
    PreparedCall s t w x req sk live keep := by
  have start := run.started a.openCall a.closeCall.normal
  have prog := run.launch a.openCall a.closeCall.normal a.closeCall.target a.closeCall.build
  obtain ⟨reach,retained⟩ := a.sign run room
  have prior := (a.openCall.start run.save).2
  have forward := Recovery.endpoint_forward run a.closeCall.normal a.closeCall.target
  have site := prog.build_site reach forward (prior.trans (retained.restrict a.closeCall.retained))
  refine ⟨start,?_,?_,?_,?_,run.decision.ordered,run.decision.valid⟩
  · rw [a.openCall.endpoint];exact prog
  · rw [a.openCall.endpoint];exact reach
  · rw [a.openCall.endpoint];exact site
  · rw [a.openCall.endpoint];exact retained

end Discv5.RecordChange.X86_64
