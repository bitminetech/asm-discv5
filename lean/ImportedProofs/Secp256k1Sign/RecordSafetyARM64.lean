import ImportedProofs.Secp256k1Sign.RecordWrapperCoverageARM64

namespace Discv5.RecordBuild.ARM64
open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.Hash.ARM64 (CallWords CallTrace)
open Discv5.Copy.ARM64 (Observation)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions decodedEvents)
open Discv5.IDSign.ARM64 (Nested Scheduled)
set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] reference signature wire


open Crypto.Baseline (AccessEvent CallAccess)
variable {scope : BorrowScope} {s t u : State} {l : LinkLayout} {base state work : Address}
    {x : Input} {sk : Vector UInt8 32}

open Crypto.Baseline (EnvironmentAccess DataRace borrow_accesses_race_free)

structure Loans (l : LinkLayout) (link : HashLink) (scope : BorrowScope) (a : Authority)
    (i : State) (x : Input) (sk : Vector UInt8 32) : Prop where
  resources : Resources l link scope a i x sk
  wrapper : LocalLoans i.pc (statePtr i) (workPtr i) scope
  helper : LeafLoans l i.pc (statePtr i) (workPtr i) scope
  digest : DigestText l i.pc link scope

/-- Group by producer for the access audit. The observed run keeps instruction order. -/
def accesses (trace : List RLPUInt.ARM64.Access) (fields : List RoundEvents)
    (more : Option ContinuationEvents) (obs : WrapperTrace) (out : State) :=
  (wrapperEvents obs fields more out).map observedAccessEvent ++
    helpers trace fields more ++ cryptoEvents more

variable {a : Authority} {link : HashLink} {fpcr : BitVec 32} {tick : Nat}
    {env : BorrowEnvironment scope (fun _ => True)} {trace fields more obs}
    (h : Observed l link a fpcr s x sk env tick t trace fields more obs)
    (loan : Loans l link scope a s x sk)

include h loan

theorem Observed.safe : Allowed scope (accesses trace fields more obs t) := by
  have localSteps := h.covered loan.resources.before loan.resources.room.toSpace
  have leaves := h.execution.helpers loan.helper
  have crypto := h.execution.crypto loan.digest
  exact ((localSteps.allowed loan.wrapper).append leaves).append crypto

theorem Observed.race_free :
    ∀ e ∈ accesses trace fields more obs t, ∀ peer, EnvironmentAccess scope peer → ¬DataRace e peer :=
  fun e hit _ ok => borrow_accesses_race_free _ _ _ (h.safe loan e hit) ok

theorem Observed.no_effects :
    ∀ e ∈ accesses trace fields more obs t, (∀ q, ¬e.releases q) ∧ (∀ q, ¬e.changesProtection q) :=
  fun e hit => (h.safe loan e hit).2.2

end Discv5.RecordBuild.ARM64
