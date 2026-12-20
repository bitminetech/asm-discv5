import ImportedProofs.Secp256k1Sign.RecordWrapperCoverageX86_64

namespace Discv5.RecordBuild.X86_64
open X86
open Crypto.Baseline (Authority BorrowScope)
open Discv5.Baseline (Address Region)
open Crypto.X86_64 (byteView read64_write64)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Environment Event)
open Discv5.IDSign.X86_64 (Nested Preserved Scheduled)
open Discv5.IDVerify.X86_64.CallerABI (returnPC)
open Discv5.Copy.X86_64 (Observation)
open Discv5.Hash.X86_64 (allEvents)
open Discv5.IDSign.X86_64 (TextBounds)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
attribute [local irreducible] reference signature wire


open Crypto.Baseline (AccessEvent CallAccess)
variable {scope : BorrowScope} {s t u : Cpu} {l : LinkLayout} {base state work : Address}
    {x : Input} {sk : Vector UInt8 32}

open Crypto.Baseline (EnvironmentAccess DataRace borrow_accesses_race_free)

structure Loans (l : LinkLayout) (link : HashLink) (scope : BorrowScope) (a : Authority)
    (i : Cpu) (x : Input) (sk : Vector UInt8 32) : Prop where
  resources : Resources l link scope a i x sk
  wrapper : LocalLoans i.rip (statePtr i) (workPtr i) scope

/-- Group by producer for the access audit. The observed run keeps instruction order. -/
def accesses (trace : List RLPUInt.X86_64.Access) (fields : List RoundEvents)
    (more : Option ContinuationEvents) (obs : WrapperTrace) (out : Cpu) :=
  (wrapperEvents obs fields more out).map reported ++
    helpers trace fields more ++ cryptoEvents more

variable {a : Authority} {link : HashLink} {tick : Nat}
    {env : Environment scope} {trace fields more obs}
    (h : Observed l link a s x sk env tick t trace fields more obs)
    (loan : Loans l link scope a s x sk)

include h loan

theorem Observed.safe : Allowed scope (accesses trace fields more obs t) := by
  have localSteps := h.covered loan.resources.before
  have leaves := h.execution.helpers loan.resources.rights
  have crypto := h.execution.crypto loan.resources.rights
  exact ((localSteps.allowed loan.wrapper).append leaves).append crypto

theorem Observed.race_free :
    ∀ e ∈ accesses trace fields more obs t, ∀ peer, EnvironmentAccess scope peer → ¬DataRace e peer :=
  fun e hit _ ok => borrow_accesses_race_free _ _ _ (h.safe loan e hit) ok

theorem Observed.no_effects :
    ∀ e ∈ accesses trace fields more obs t, (∀ q, ¬e.releases q) ∧ (∀ q, ¬e.changesProtection q) :=
  fun e hit => (h.safe loan e hit).2.2

end Discv5.RecordBuild.X86_64
