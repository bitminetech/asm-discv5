import Proofs.Baseline
import ImportedProofs.Secp256k1Sign.StepBoundDataX86_64

namespace Discv5.Step.X86_64

open X86
open Zero.ARM64 (Within)
open Crypto.X86_64 (byteView byteView_read byteView_read64)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000
open Crypto.Baseline (EnvironmentAccess DataRace)

/-- The three sets protect the caller during validation, reseeding and dispatch.
    Permissions for child calls are required only at reachable call sites. -/
structure Invocation (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word) where
  cpu : Cpu
  input : Input
  eventCapacity : Nat
  validation : Word → Prop
  digest : Word → Prop
  retained : Word → Prop
  layout : Geometry base cpu input eventCapacity
  permit : Permit validation digest retained l A base cpu input
  scan : ScanPermission l A base cpu input

structure Execution where
  surveyed : Cpu
  before : Cpu
  final : Cpu

variable {l : LinkLayout} {A : Crypto.Baseline.Authority} {base : Word}

def Ran (a : Invocation l A base) (z : Execution) :=
  Completed a.validation a.digest a.retained l A base a.cpu z.surveyed z.before z.final a.input

def Logged (a : Invocation l A base) (z : Execution) (tr : Report) :=
  Observed a.validation a.digest a.retained l A base a.cpu z.surveyed z.before z.final a.input tr

def trace (a : Invocation l A base) (z : Execution) (tr : Report) :=
  localTrace a.cpu z.before a.input tr

def Invocation.space (a : Invocation l A base) := storage base a.cpu a.input a.eventCapacity

def Implements (a : Invocation l A base) (z : Execution) :=
  Agreement l A base a.cpu z.final a.input ∧
    ∀ es, a.input.check = .ready es → ∃ x y w, Services l A base a.cpu x y w z.final a.input es

def Returns (a : Invocation l A base) (z : Execution) :=
  IDVerify.X86_64.CallerABI.Returned a.cpu z.before z.final ∧ z.final.mem = z.before.mem

def Safe (a : Invocation l A base) (z : Execution) (tr : Report) :=
  a.space.good ∧ a.space.separated ∧
  BoundData a.digest a.retained l A base a.cpu z.surveyed z.before a.input tr ∧
  (trace a z tr).safe a.space.scope ∧ Implements a z

def Bounded (a : Invocation l A base) (z : Execution) (tr : Report) :=
  (trace a z tr).bounded a.input ∧ stackProfile.fits ∧
  (∀ edge offset, offset < stackProfile.child edge →
    stackTop a.cpu - stackProfile.limit ≤ stackTop a.cpu - stackProfile.retained - (offset+1) ∧
    stackTop a.cpu - stackProfile.retained - (offset+1) < stackTop a.cpu - stackProfile.retained) ∧
  Implements a z

def Concurrent (a : Invocation l A base) (z : Execution) (tr : Report) :=
  (∀ q, a.space.scope.shared q → ¬a.space.scope.exclusive q) ∧
  ∀ rows ∈ (trace a z tr).blocks, ∀ row ∈ rows, ∀ d ∈ row.getD [],
    Crypto.Baseline.CallAccess a.space.scope (transfer d).event ∧
      ∀ peer, EnvironmentAccess a.space.scope peer → ¬DataRace (transfer d).event peer

def Effects (a : Invocation l A base) (z : Execution) (tr : Report) :=
  Implements a z ∧ (tr.step.status ≠ 0 → RolledBack a.cpu z.final a.input) ∧
  ∀ rows ∈ (trace a z tr).blocks, ∀ row ∈ rows, ∀ d ∈ row.getD [], ∀ q,
    ¬(transfer d).event.releases q ∧ ¬(transfer d).event.changesProtection q

/-- Public inputs include addresses, event bytes, time and capacities.
    The node key and fresh entropy can vary. Each reached service compares
    its public inputs and permitted disclosures under its own policy. -/
def SamePublic (a b : Invocation l A base) :=
  a.eventCapacity = b.eventCapacity ∧
    Shared a.validation a.digest a.retained b.validation b.digest b.retained
      l A base a.cpu b.cpu a.input b.input

def Paired (a b : Invocation l A base) (z w : Execution) (u v : Report) :=
  Logged a z u ∧ Logged b w v ∧
  ChildPair a.digest a.retained b.digest b.retained l A base a.input b.input
    z.surveyed w.surveyed z.before w.before ∧ trace a z u = trace b w v

def Disclosed (a b : Invocation l A base) (z w : Execution) (u v : Report) :=
  Implements a z ∧ Implements b w ∧ u.step.status = v.step.status ∧
  u.step.calls = v.step.calls ∧
  ∀ es, a.input.check = .ready es →
    (Discv5.Step.start a.input es).work = (Discv5.Step.start b.input es).work ∧
    (Discv5.Step.start a.input es).now = (Discv5.Step.start b.input es).now

def requirements : Discv5.Baseline.Requirements where
  image := archiveBytes false
  reference := ∀ (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word) (a : Invocation l A base) (z : Execution), Ran a z →
    Implements a z
  abi := ∀ (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word) (a : Invocation l A base) (z : Execution), Ran a z →
    Returns a z
  memorySafety := ∀ (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word) (a : Invocation l A base) (z : Execution), Ran a z →
    ∃ tr, Logged a z tr ∧ Safe a z tr
  termination := ∀ (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word) (a : Invocation l A base),
    (∃ z, Ran a z) ∧ ∀ z, Ran a z → ∃ tr, Logged a z tr ∧ Bounded a z tr
  concurrency := ∀ (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word) (a : Invocation l A base) (z : Execution), Ran a z →
    ∃ tr, Logged a z tr ∧ Safe a z tr ∧ Concurrent a z tr
  publicTrace := ∀ (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word) (a b : Invocation l A base), SamePublic a b →
    (∀ z w u v, Logged a z u → Logged b w v → trace a z u = trace b w v) ∧
    ∃ z w u v, Paired a b z w u v
  disclosure := ∀ (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word) (a b : Invocation l A base), SamePublic a b →
    ∀ z w u v, Logged a z u → Logged b w v → Disclosed a b z w u v
  timing := ∀ (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word) (a b : Invocation l A base), SamePublic a b →
    ∀ z w u v, Logged a z u → Logged b w v → ∀ cost : LocalTrace → Nat,
      cost (trace a z u) = cost (trace b w v)
  effects := ∀ (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word) (a : Invocation l A base) (z : Execution), Ran a z →
    ∃ tr, Logged a z tr ∧ Effects a z tr

end Discv5.Step.X86_64

namespace X86_64.discv5_step

abbrev requirements := Discv5.Step.X86_64.requirements

end X86_64.discv5_step
