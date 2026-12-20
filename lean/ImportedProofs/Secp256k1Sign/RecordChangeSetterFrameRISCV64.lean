import ImportedProofs.Secp256k1Sign.RecordChangeLaunchRISCV64

import ImportedProofs.Secp256k1Sign.RecordChangeCarryRISCV64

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


open Discv5.RecordBuild.RISCV64 (statePtr)

variable {layout otherLayout : TranslatedMemory} {p : Placement} {c : Copy.RISCV64.Placement}
    {s t u v : CPU} {m n k d l w out : RegisterMachine} {x : Input} {req : Request}
    {sk other : Vector UInt8 32} {live keep : Address → Prop} {e : EntrySet.Entry}
    {snapshot : List Copy.RISCV64.Access}

theorem EntryRound.frame {rc tr}
    (loan : EntryLoan layout p c s m x e sk live)
    (r : EntryRound p s t k out x e sk rc tr)
    (one : VirtualState layout k (toEntry s.pc t)) (two : VirtualState layout out v)
    (seen : ∀ q, keep q → layout.observed q)
    (off : ∀ q, keep q → ¬OwnsWrite p k (p.physical q)) :
    Retained keep t.mem.read8 v.mem.read8 := by
  have tag : kind t ≠ 4#64 := by
    have evt := r.start.event
    cases evt with
    | entry tag => rw [kind,tag];decide
    | endpoint _ impossible => cases impossible
  obtain ⟨_,_,_,_,_,_,_,_,mem⟩ := enter_entry t s.pc r.start.pc tag
  intro q hq
  have eq := entry_retains r.entered.entry r.run off q hq
  simp only [view,loan.physical,loan.save.physical] at eq
  have first := one.ram _ (seen q hq)
  rw [mem] at first
  exact (two.ram _ (seen q hq)).symm.trans (eq.trans first)

theorem EndpointRound.frame {rc tr}
    (loan : EndpointLoan layout p c s m x req sk live)
    (r : EndpointRound p s t k out x req sk rc tr)
    (one : VirtualState layout k (toEndpoint s.pc t)) (two : VirtualState layout out v)
    (seen : ∀ q, keep q → layout.observed q)
    (off : ∀ q, keep q → ¬SetEndpoint.RISCV64.OwnsPhysical p k (p.physical q)) :
    Retained keep t.mem.read8 v.mem.read8 := by
  have tag : kind t = 4#64 := by
    have evt := r.start.event
    cases evt with
    | entry => have contra := loan.endpoint; contradiction
    | endpoint tag => exact tag
  obtain ⟨_,_,_,_,_,mem⟩ := enter_endpoint t s.pc r.start.pc tag
  intro q hq
  have eq := endpoint_retains r.entered.entry r.run off q hq
  simp only [view,loan.physical,loan.save.physical] at eq
  have first := one.ram _ (seen q hq)
  rw [mem] at first
  exact (two.ram _ (seen q hq)).symm.trans (eq.trans first)

end Discv5.RecordChange.RISCV64
