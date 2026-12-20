import ImportedProofs.Secp256k1Sign.RecordFrontBoundARM64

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


open Crypto.Secp256k1.Sign.ARM64 (instructionBudget)

def tailTicks (tail : Option TailEvents) :=
  tailCalls tail + match tail with
    | none => 0
    | some e => 4 + 3 + 3 + 6 + if e.length ≤ 300 then 5 else 0

theorem tail_limit (tail : Option TailEvents) : tailTicks tail ≤ tailCalls tail + 21 := by
  cases tail with
  | none => simp [tailTicks]
  | some e => simp only [tailTicks];split <;> omega

theorem status_limit (s : State) :
    (decodedEvents (statusOps (s.readReg64 .x0)) s).length ≤ 4 := by
  rw [Crypto.HMACSHA256.ARM64.decodedEvents_length,statusOps]
  split
  · exact Nat.le_refl _
  · exact Nat.le_succ _

def ticks (trace : List RLPUInt.ARM64.Access) (fields : List RoundEvents)
    (more : Option ContinuationEvents) :=
  (match more with
   | none => 12 + trace.length + 3 + (fields.map RoundEvents.ticks).sum + 5
   | some (e,sign,status,tail) => e.ticks + sign.length + status.length + tailTicks tail) + leave.length

noncomputable def budget (l : LinkLayout) (i : State) (x : Input) :=
  frontBudget x + instructionBudget false .linux (target l i.pc .sign) +
    4 + 21 + 3089 + leave.length

theorem Execution.bound {l link a fpcr i x sk scope} {env : BorrowEnvironment scope (fun _ => True)}
    {tick out trace fields more}
    (h : Execution l link a fpcr i x sk env tick out trace fields more) :
    ticks trace fields more ≤ budget l i x := by
  cases h with
  | decline _ first _ =>
    obtain ⟨pref,_,rounds⟩ := first.bound
    simp only [ticks,budget,frontBudget]
    omega
  | @signed _ _ _ _ _ _ _ _ signer _ tailEvents front _ _ sign _ tail _ _ =>
    have pref := front.bound
    have signed := sign.2.2.2.1
    have trailing := tail.bound
    have lim := tail_limit tailEvents
    have status := status_limit signer
    simp only [ticks,budget]
    omega

end Discv5.RecordBuild.ARM64
