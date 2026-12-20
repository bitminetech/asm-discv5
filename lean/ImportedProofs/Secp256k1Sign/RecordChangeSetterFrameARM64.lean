import ImportedProofs.Secp256k1Sign.RecordChangeLaunchARM64

import ImportedProofs.Secp256k1Sign.RecordChangeCarryARM64
import ImportedProofs.Secp256k1Sign.RecordChangeAccessARM64

namespace Discv5.RecordChange.ARM64

open Discv5.EntrySet.ARM64
open Discv5.RecordBuild (StateInput Input stateAt)
open Discv5.RecordBuild.Change
open Discv5.Baseline (Address)
open Arm64

set_option maxHeartbeats 4000000
set_option maxRecDepth 38000
attribute [local irreducible] toEntry toEndpoint


open Discv5.RecordBuild.ARM64 (statePtr)

variable {s t u v : State} {x : Input} {req : Request} {sk other : Vector UInt8 32}
    {live keep : Address → Prop} {e : EntrySet.Entry}

theorem EntryRound.frame {snapshot tr}
    (loan : EntryLoan s x e sk live)
    (r : EntryRound s t v x e sk snapshot tr)
    (text : ∀ q, (s.mem.perm q).x = true → keep q)
    (off : ∀ q, keep q → ¬(entrySite s e).stack.Contains q ∧ ¬(entrySite s e).table.Contains q) :
    Resident keep t.mem v.mem := by
  have shape := (loan.ready r.save).2.1
  have retained := entry_retains (live := keep) r.entered.entry r.run (by
    intro q hq
    have sep := off q hq
    rw [← shape] at sep
    exact sep)
  have resident := (loan.start r.save).2
  have tag : kind t ≠ 4#64 := by
    have evt := r.start.event
    cases evt with
    | entry tag => rw [kind,tag];decide
    | endpoint _ impossible => cases impossible
  have read := resident.canRead loan.read
  rw [← r.start.regs.2.2.2.1] at read
  have key := resident.canRead loan.key
  rw [← r.start.regs.2.2.2.1] at key
  have value := resident.canRead loan.value
  rw [← r.start.regs.2.2.2.1] at value
  obtain ⟨_,_,_,_,_,_,_,_,_,mem⟩ := enter_entry t s.pc r.start.pc tag read key value
  rw [mem] at retained
  have reads := entry_reads r.entered.entry r.run
  have perms := (_root_.ARM64.discv5_entry_set.equal.memorySafety _ _ _
    r.entered.entry r.run).2
  rw [mem] at reads perms
  refine ⟨perms,reads,?_,retained⟩
  intro q exec
  rw [resident.perm] at exec
  exact text q exec

theorem EndpointRound.frame {snapshot tr}
    (loan : EndpointLoan s x req sk live)
    (r : EndpointRound s t v x req sk snapshot tr)
    (text : ∀ q, (s.mem.perm q).x = true → keep q)
    (off : ∀ q, keep q → ¬(endpointSite s).stack.Contains q ∧ ¬(endpointSite s).table.Contains q) :
    Resident keep t.mem v.mem := by
  have shape := (loan.ready r.save).2.1
  have retained := endpoint_retains (live := keep) r.entered.entry r.run (by
    intro q hq
    have sep := off q hq
    rw [← shape] at sep
    exact sep)
  have resident := (loan.start r.save).2
  have tag : kind t = 4#64 := by
    have evt := r.start.event
    cases evt with
    | entry => have contra := loan.endpoint; contradiction
    | endpoint tag => exact tag
  have read := resident.canRead loan.read
  rw [← r.start.regs.2.2.2.1] at read
  obtain ⟨_,_,_,_,_,_,mem⟩ := enter_endpoint t s.pc r.start.pc tag read
  rw [mem] at retained
  have reads := endpoint_reads r.run.1
  have perms := (_root_.ARM64.discv5_set_endpoint.equal.memorySafety _ _ _
    r.entered.entry r.run).2.2
  rw [mem] at reads perms
  refine ⟨perms,reads,?_,retained⟩
  intro q exec
  rw [resident.perm] at exec
  exact text q exec

end Discv5.RecordChange.ARM64
