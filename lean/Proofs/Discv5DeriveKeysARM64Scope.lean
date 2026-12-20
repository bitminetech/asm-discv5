import Proofs.Discv5DeriveKeysARM64Platform

namespace Discv5.DeriveKeys.ARM64

open Arm64 (State)
open Crypto.Baseline (Region BorrowScope)
open Crypto.ARM64.Imported (BorrowEnvironment InstructionObservation)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Discv5.Hash.ARM64 (ScheduledPath)

def textRegion (p : Arm64.Program) : Region := ⟨p.base, p.code.length⟩

def scope (layout : LinkLayout) (s : State) : BorrowScope where
  shared p := (buffers s).shared p ∨ (⟨protocol s, 26⟩ : Region).Contains p ∨
    (Crypto.Secp256k1.ECDH.ARM64.constants (ecdhBase layout s)).Contains p ∨ ∃ b, (textRegion (Text.part layout s b)).Contains p
  exclusive p := (stack s).Contains p ∨ (buffers s).output.Contains p

/-- The caller supplies aligned ordinary memory, argument lifetimes and
the stack. The loader supplies the executable words and read-only tables.
Permissions here are the rights lent to this invocation. -/
structure Invocation (layout : LinkLayout) where
  cpu : State
  entry : Resources layout cpu
  code : Wrapper layout cpu
  text : Text.Resident layout cpu cpu.mem
  rights : ScopedPermissions (scope layout cpu) cpu.mem
  apart : ∀ p, (scope layout cpu).shared p → ¬(scope layout cpu).exclusive p
  continuation : ¬(scope layout cpu).protected (cpu.readReg64 .lr)

variable {layout : LinkLayout}

abbrev Invocation.Environment (c : Invocation layout) :=
  BorrowEnvironment (scope layout c.cpu) (fun _ => True)

def Invocation.Scheduled (c : Invocation layout) (env : c.Environment)
    (tick : Nat) (events : List InstructionObservation) (out : State) : Prop :=
  ScheduledPath (program c.cpu.pc layout) env tick c.cpu events out ∧
    out.pc = c.cpu.readReg64 .lr ∧ ∀ e ∈ events, e.pc ≠ c.cpu.readReg64 .lr

end Discv5.DeriveKeys.ARM64
