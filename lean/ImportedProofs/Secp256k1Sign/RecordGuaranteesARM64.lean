import ImportedProofs.Secp256k1Sign.RecordPlatformARM64

import ImportedProofs.Secp256k1Sign.RecordOutcome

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

variable {l : LinkLayout} {link : HashLink} {scope scope' : BorrowScope} {a b : Authority}
  {i j s t u v : State} {x : Input} {sk sk' : Vector UInt8 32} {fpcr fpcr' : BitVec 32}
  {e : FrontEvents} {c : Nested false .linux (target l i.pc .sign)}
  {env : BorrowEnvironment scope (fun _ => True)} {tick : Nat}

theorem Observed.guarantees {out seqBytes fields more obs}
    (entry : Resources l link scope a i x sk)
    (h : Observed l link a fpcr i x sk env tick out seqBytes fields more obs) :
    PublicationResult i.mem (runDecoded leave out).mem (statePtr i) ((runDecoded leave out).readReg64 .x0) x sk ∧
    (Returned i (runDecoded leave out) ∧
      Crypto.HMACSHA256.ARM64.FinishPlatform i (runDecoded leave out)) ∧
    (∀ q, scope.protected q → ¬footprint (statePtr i) (workPtr i) q →
      (runDecoded leave out).mem.cells q = i.mem.cells q) ∧
    ticks seqBytes fields more ≤ budget l i x := by
  have run := h.execution
  exact ⟨run.exit_path.result.published entry.data.valid,⟨run.exit_path.abi,run.platform⟩,
    run.frame entry.room,run.bound⟩

theorem Resources.witness (entry : Resources l link scope a i x sk)
    (fpcr : BitVec 32) (env : BorrowEnvironment scope (fun _ => True)) (tick : Nat) :
    ∃ out seqBytes fields more obs, Observed l link a fpcr i x sk env tick out seqBytes fields more obs := by
  obtain ⟨out,_,seqBytes,fields,more,_,obs,run,_,_,_⟩ :=
    entry.observed entry fpcr fpcr env env tick tick ⟨rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨out,seqBytes,fields,more,obs,run⟩

end Discv5.RecordBuild.ARM64
