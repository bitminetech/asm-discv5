import Proofs.Discv5DeriveKeysX86_64Limit

namespace Discv5.DeriveKeys.X86_64

open X86
open Crypto.Baseline (Authority Region BorrowScope)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority localBodies shaAddress)
open Crypto.X86_64 (imageRegion)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC)

def scope (layout : LinkLayout) (s : Cpu) : BorrowScope where
  shared p := (buffers s).shared p ∨ (⟨protocol s, 26⟩ : Region).Contains p ∨
    (ecdhImage layout s).Contains p ∨ (copyRegion s).Contains p ∨
    (⟨s.rip, extent⟩ : Region).Contains p ∨
    (imageRegion (shaAddress (hmacBase layout s))).Contains p ∨
    ∃ r ∈ localBodies, (textRegion (hmacBase layout s) r).Contains p
  exclusive p := (stack s).Contains p ∨ (buffers s).output.Contains p

/-- The caller supplies an ordinary stack including its return slot,
disjoint output and a clear direction flag. The loader supplies the image
and static targets. The authority is restricted to this invocation. -/
structure Invocation (layout : LinkLayout) where
  cpu : Cpu
  authority : Authority
  entry : Wrapper layout cpu authority
  rights : ScopedAuthority (scope layout cpu) authority
  apart : ∀ p, (scope layout cpu).shared p → ¬(scope layout cpu).exclusive p
  continuation : Detached layout cpu

variable {layout : LinkLayout}

abbrev Invocation.Environment (c : Invocation layout) :=
  Crypto.X86_64.Environment (scope layout c.cpu)

def Invocation.Scheduled (c : Invocation layout) (env : c.Environment)
    (tick : Nat) (events : List InstructionObservation) (out : Cpu) : Prop :=
  Schedule layout c.cpu c.authority env tick c.cpu events out ∧ out.rip = returnPC c.cpu

end Discv5.DeriveKeys.X86_64
