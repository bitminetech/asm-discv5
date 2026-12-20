import ImportedProofs.Secp256k1Sign.RecordChangeBuildSiteARM64

import ImportedProofs.Secp256k1Sign.RecordChangeTrailARM64

namespace Discv5.RecordChange.ARM64

open Discv5.RecordBuild
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.ARM64
open Discv5.Baseline (Address)
open Arm64 Crypto.ARM64.Imported

set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] RecordBuild.reference RecordBuild.signature Change.wire

variable {l : LinkLayout} {base : Address} {x : Input} {req : Request}
    {capacity used : Nat} {before saved : StateBytes}

open Crypto.Baseline (AccessEvent)
variable {parent : Address} {s : State}


open Crypto.HMACSHA256.ARM64 (writeWords_perm)

variable {t w : State} {sk : Vector UInt8 32} {live keep : Address → Prop}
    {event : EntrySet.Entry}

structure PreparedCall (s t w : State) (x : Input) (req : Request) (sk : Vector UInt8 32)
    (live keep : Address → Prop) : Prop where
  start : Started s t w x req sk
  progress : Progress s.pc req.endpoint t w x req sk (stateAt s.mem (rootPtr s))
    (window t.mem.read8 (tmpPtr s))
  reach : Reached s (afterSetter req.endpoint w) (signingCall (afterSetter req.endpoint w)) x req sk
  site : BuildSite s (signingCall (afterSetter req.endpoint w)) live
  stable : Retained keep t.mem.read8 (signingCall (afterSetter req.endpoint w)).mem.read8
  ordered : Ordered x
  valid : req.Valid

theorem Recovery.EntryFallback.prepare_call {snapshot tr}
    (a : Recovery.EntryFallback s x event sk live keep)
    (run : EntryRound s t w x event sk snapshot tr)
    (room : full x (Request.entry event).writes = false) :
    PreparedCall s t w x (.entry event) sk live keep := by
  have start := run.started a.openCall
  have prog := run.launch a.openCall a.closeCall.seq
  obtain ⟨reach,retained⟩ := a.sign run room
  have prior := (a.openCall.start run.save).2
  have frame := run.frame a.openCall (fun q ok => a.closeCall.retained q (a.openCall.code q ok)) a.apart
  have res : Resident live s.mem w.mem :=
    ⟨fun q => (frame.perm q).trans (prior.perm q),
      fun q n ok => frame.reads _ _ (prior.reads q n ok),prior.text,
      prior.bytes.trans (frame.bytes.restrict a.closeCall.retained)⟩
  have site := prog.build_site reach res (prior.bytes.trans (retained.restrict a.closeCall.retained))
  exact ⟨start,prog,reach,site,retained,run.decision.ordered,run.decision.valid⟩

theorem Recovery.EndpointFallback.prepare_call {snapshot tr}
    (a : Recovery.EndpointFallback s x req sk live keep)
    (run : EndpointRound s t w x req sk snapshot tr)
    (room : full x req.writes = false) :
    PreparedCall s t w x req sk live keep := by
  have start := run.started a.openCall
  have prog := run.launch a.openCall a.closeCall.seq
  obtain ⟨reach,retained⟩ := a.sign run room
  have prior := (a.openCall.start run.save).2
  have frame := run.frame a.openCall (fun q ok => a.closeCall.retained q (a.openCall.code q ok)) a.apart
  have res : Resident live s.mem w.mem :=
    ⟨fun q => (frame.perm q).trans (prior.perm q),
      fun q n ok => frame.reads _ _ (prior.reads q n ok),prior.text,
      prior.bytes.trans (frame.bytes.restrict a.closeCall.retained)⟩
  have site := prog.build_site reach res (prior.bytes.trans (retained.restrict a.closeCall.retained))
  refine ⟨start,?_,?_,?_,?_,run.decision.ordered,run.decision.valid⟩
  · rw [a.openCall.endpoint];exact prog
  · rw [a.openCall.endpoint];exact reach
  · rw [a.openCall.endpoint];exact site
  · rw [a.openCall.endpoint];exact retained

end Discv5.RecordChange.ARM64
