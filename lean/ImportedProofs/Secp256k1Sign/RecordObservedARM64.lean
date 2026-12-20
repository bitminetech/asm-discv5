import ImportedProofs.Secp256k1Sign.RecordClosingARM64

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


abbrev WrapperTrace := OpeningEvents × Option (SiteTrace × Option (SiteTrace × Option StoreTrace))

inductive Observed (l : LinkLayout) (link : HashLink) {scope : BorrowScope} (a : Authority)
    (fpcr : BitVec 32) (i : State) (x : Input) (sk : Vector UInt8 32)
    (env : BorrowEnvironment scope (fun _ => True)) (tick : Nat) :
    State → List RLPUInt.ARM64.Access → List RoundEvents →
    Option (FrontEvents × List InstructionObservation × List InstructionObservation × Option TailEvents) → WrapperTrace → Prop where
  | decline {out trace history seen}
      (long : 233 < (payload x).length)
      (first : PayloadRun l x sk i out trace history)
      (start : Opening l x sk i trace history out seen)
      (exit : ReturnPath i x sk out) :
      Observed l link a fpcr i x sk env tick out trace history none (seen,none)
  | signed {s t u v e c actual events signer out tailEvents seen storage}
      (front : Front l link scope a fpcr i x sk s t u v e c)
      (cpu : CPUProjection c.cpu = CPUProjection actual)
      (cells : SameCellsOn scope.protected c.cpu.mem actual.mem)
      (sign : Scheduled c env (tick + e.ticks) actual events signer)
      (resume : SignRetired i.pc (statePtr i) i x sk i.mem signer)
      (tailRun : RecordTail l i.pc (statePtr i) (workPtr i) x sk i.mem (afterSign signer) out tailEvents)
      (start : Opening l x sk i e.sequenceBytes e.fields s seen)
      (last : Closing l i.pc (statePtr i) (workPtr i) x sk i.mem (afterSign signer) out tailEvents storage)
      (writes : RecordWrite (statePtr i) (workPtr i) false (afterSign signer).mem out.mem)
      (exit : ReturnPath i x sk out) :
      Observed l link a fpcr i x sk env tick out e.sequenceBytes e.fields
        (some (e,events,decodedEvents (statusOps (signer.readReg64 .x0)) signer,tailEvents))
        (seen,some (frontSites l s t u v,storage))

variable {l : LinkLayout} {link : HashLink} {scope scope' : BorrowScope} {a b : Authority}
  {i j s t u v : State} {x : Input} {sk sk' : Vector UInt8 32} {fpcr fpcr' : BitVec 32}
  {e : FrontEvents} {c : Nested false .linux (target l i.pc .sign)}
  {env : BorrowEnvironment scope (fun _ => True)} {tick : Nat}

theorem Observed.execution {out trace history more obs}
    (h : Observed l link a fpcr i x sk env tick out trace history more obs) :
    Execution l link a fpcr i x sk env tick out trace history more := by
  cases h with
  | decline long first _ exit => exact .decline long first exit
  | signed front cpu cells sign resume tail _ _ writes exit => exact .signed front cpu cells sign resume tail writes exit

end Discv5.RecordBuild.ARM64
