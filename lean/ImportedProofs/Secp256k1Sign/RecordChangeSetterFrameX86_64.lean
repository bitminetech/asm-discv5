import ImportedProofs.Secp256k1Sign.RecordChangeLaunchX86_64

import ImportedProofs.Secp256k1Sign.RecordChangeCarryX86_64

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

open Discv5.RecordBuild.X86_64 (statePtr)

variable {s t u v : Cpu} {x : Input} {req : Request} {sk other : Vector UInt8 32}
    {live keep : Address → Prop} {e : EntrySet.Entry} {g k : Grants}

theorem EntryRound.frame {snapshot tr}
    (loan : EntryLoan g s x e sk live)
    (r : EntryRound g s t v x e sk snapshot tr)
    (push : ∀ q, keep q → 8 ≤ (q - (s.regs.rsp - 56 - 8)).toNat)
    (off : ∀ q, keep q → ¬(entrySite s e).stack.Contains q ∧ ¬(entrySite s e).table.Contains q) :
    Retained keep t.mem.read v.mem.read := by
  have shape := (loan.ready r.save).2.1
  have retained := entry_retains (live := keep) r.entered.entry r.run (by
    intro q hq
    have sep := off q hq
    rw [← shape] at sep
    exact sep)
  have tag : kind t ≠ 4#64 := by
    have evt := r.start.event
    cases evt with
    | entry tag => rw [kind,tag];decide
    | endpoint _ impossible => cases impossible
  obtain ⟨_,_,_,_,_,_,_,_,_,mem⟩ := enter_entry t s.rip r.start.pc r.start.regs.1 tag loan.fall loan.target
  rw [mem] at retained
  refine Retained.trans ?_ retained
  intro q hq
  exact Crypto.HMACSHA256.X86_64.store64_outside _ _ _ _ (by rw [r.start.stack];exact push q hq)

theorem EndpointRound.frame {snapshot tr}
    (loan : EndpointLoan g s x req sk live)
    (r : EndpointRound g s t v x req sk snapshot tr)
    (push : ∀ q, keep q → 8 ≤ (q - (s.regs.rsp - 56 - 8)).toNat)
    (off : ∀ q, keep q → ¬(endpointSite s).stack.Contains q ∧ ¬(endpointSite s).table.Contains q) :
    Retained keep t.mem.read v.mem.read := by
  have shape := (loan.ready r.save).2.1
  have retained := endpoint_retains (live := keep) r.entered.entry r.run (by
    intro q hq
    have sep := off q hq
    rw [← shape] at sep
    exact sep)
  have tag : kind t = 4#64 := by
    have evt := r.start.event
    cases evt with
    | entry => have contra := loan.endpoint; contradiction
    | endpoint tag => exact tag
  obtain ⟨_,_,_,_,_,_,mem⟩ := enter_endpoint t s.rip r.start.pc r.start.regs.1 tag loan.fall loan.target
  rw [mem] at retained
  refine Retained.trans ?_ retained
  intro q hq
  exact Crypto.HMACSHA256.X86_64.store64_outside _ _ _ _ (by rw [r.start.stack];exact push q hq)

end Discv5.RecordChange.X86_64
