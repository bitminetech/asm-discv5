import ImportedProofs.Secp256k1Sign.RecordChangeBuildSiteRISCV64

import ImportedProofs.Secp256k1Sign.RecordChangeTrailRISCV64

namespace Discv5.RecordChange.RISCV64

open Discv5.RecordBuild
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.RISCV64
open Discv5.Baseline (Address)
open LeanRV64D Crypto.RISCV64
open Discv5.Copy.RISCV64 (Placement)
open Discv5.Reseed.RISCV64 (TranslatedMemory)

set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] RecordBuild.reference RecordBuild.signature Change.wire

variable {l : LinkLayout} {layout : TranslatedMemory} {p : Placement} {x : Input} {req : Request}
    {capacity used : Nat} {before saved : StateBytes}

open Discv5.Reseed.RISCV64 (VirtualState NativeEffects)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Crypto.RISCV64.SailPort
variable {parent : Address} {s : CPU}




variable {t w : CPU} {sk : Vector UInt8 32} {live keep : Address → Prop}
    {event : EntrySet.Entry} {b : Bucket.RISCV64.Placement} {m n k out : RegisterMachine}

structure PreparedCall (s t w : CPU) (x : Input) (req : Request) (sk : Vector UInt8 32)
    (live keep : Address → Prop) : Prop where
  start : Started s t w x req sk
  progress : Progress s.pc req.endpoint t w x req sk (stateAt s.mem (rootPtr s))
    (window t.mem.read8 (tmpPtr s))
  reach : Reached s (afterSetter req.endpoint w) (signingCall s.pc (afterSetter req.endpoint w)) x req sk
  site : BuildSite s (signingCall s.pc (afterSetter req.endpoint w)) live
  stable : Retained keep t.mem.read8 (signingCall s.pc (afterSetter req.endpoint w)).mem.read8
  ordered : Ordered x
  valid : req.Valid

theorem Opening.retains {snapshot}
    (a : Opening layout b p s m x req sk live) (save : Saved p s m n snapshot)
    (mapped : VirtualState layout n t)
    (seen : ∀ q, live q → layout.observed q) (off : ∀ q, live q → Outside s q) :
    Retained live s.mem.read8 t.mem.read8 := by
  intro q hq
  have eq := (a.start save mapped).2 q hq
  simp only [Bucket.RISCV64.view,a.physical,a.save.physical] at eq
  have mem : (saveCall s).mem = (openedState s).mem := by simp [saveCall,entryState,CPU.put]
  have first := a.save.mapped.ram q (seen q hq)
  rw [mem] at first
  exact (mapped.ram _ (seen q hq)).symm.trans
    (eq.trans (first.trans (preserved s q (off q hq))))

theorem Recovery.EntryFallback.prepare_call {snapshot tr rc}
    (a : Recovery.EntryFallback layout b p s m k x event sk live keep)
    (save : Saved p s m n snapshot) (ahead : EntryTransit layout b s t n k live)
    (run : EntryRound b s t k out x event sk rc tr)
    (mapped : VirtualState layout out w)
    (sub : ∀ q, live q → keep q) (off : ∀ q, live q → Outside s q)
    (room : full x (Request.entry event).writes = false) :
    PreparedCall s t w x (.entry event) sk live keep := by
  have start := run.started ahead.mapping mapped
  have prog := run.launch a.openCall ahead.mapping mapped
  obtain ⟨reach,retained⟩ := a.sign run ahead.mapping mapped room
  have prior := a.openCall.retains save ahead.mapped (fun q h => a.closeCall.seen q (sub q h)) off
  have site := prog.build_site reach (prior.trans (retained.restrict sub))
  exact ⟨start,prog,reach,site,retained,run.decision.ordered,run.decision.valid⟩

theorem Recovery.EndpointFallback.prepare_call {snapshot tr rc}
    (a : Recovery.EndpointFallback layout b p s m k x req sk live keep)
    (save : Saved p s m n snapshot) (ahead : EndpointTransit layout b s t n k live)
    (run : EndpointRound b s t k out x req sk rc tr)
    (mapped : VirtualState layout out w)
    (sub : ∀ q, live q → keep q) (off : ∀ q, live q → Outside s q)
    (room : full x req.writes = false) :
    PreparedCall s t w x req sk live keep := by
  have start := run.started a.openCall.endpoint ahead.mapping mapped
  have prog := run.launch a.openCall ahead.mapping mapped
  obtain ⟨reach,retained⟩ := a.sign run ahead.mapping mapped room
  have prior := a.openCall.retains save ahead.mapped (fun q h => a.closeCall.seen q (sub q h)) off
  have site := prog.build_site reach (prior.trans (retained.restrict sub))
  refine ⟨start,?_,?_,?_,?_,run.decision.ordered,run.decision.valid⟩
  · rw [a.openCall.endpoint];exact prog
  · rw [a.openCall.endpoint];exact reach
  · rw [a.openCall.endpoint];exact site
  · rw [a.openCall.endpoint];exact retained

end Discv5.RecordChange.RISCV64
