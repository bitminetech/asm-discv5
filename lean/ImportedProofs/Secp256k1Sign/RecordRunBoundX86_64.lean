import ImportedProofs.Secp256k1Sign.RecordFrontBoundX86_64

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


open Crypto.Secp256k1.Sign.X86_64 (instructionBudget)

def tailTicks (tail : Option TailEvents) :=
  tailCalls tail + match tail with
    | none => 0
    | some e => 5 + 4 + 4 + 5 + if e.length ≤ 300 then 5 else 0

theorem tail_limit (tail : Option TailEvents) : tailTicks tail ≤ tailCalls tail + 23 := by
  cases tail with
  | none => simp [tailTicks]
  | some e => simp only [tailTicks];split <;> omega

theorem status_limit (s : Cpu) :
    (parentTrace (statusOps s.regs.rax) s).length ≤ 5 := by
  rw [statusOps,normalize]
  split
  · exact Nat.le_refl _
  · exact Nat.le_succ _

def ticks (trace : List RLPUInt.X86_64.Access) (fields : List RoundEvents)
    (more : Option ContinuationEvents) :=
  (match more with
   | none => 11 + trace.length + 1 + (fields.map RoundEvents.ticks).sum + 2 + 5
   | some (e,sign,status,tail) => e.ticks + sign.length + status.length + tailTicks tail) + leave.length

noncomputable def budget (l : LinkLayout) (i : Cpu) (x : Input) :=
  frontBudget x + instructionBudget false .linux (childPC l i.rip .sign) +
    5 + 23 + 748 + leave.length

theorem Execution.bound {l link a i x sk scope} {env : Environment scope}
    {tick out trace fields more}
    (h : Execution l link a i x sk env tick out trace fields more) :
    ticks trace fields more ≤ budget l i x := by
  cases h with
  | decline _ first _ =>
    obtain ⟨pref,_,rounds⟩ := first.bound
    simp only [ticks,budget,frontBudget]
    omega
  | @signed _ _ _ _ _ _ _ signer _ tailEvents front sign _ tail _ _ =>
    have pref := front.bound
    have signed := sign.2.2.2.1
    have trailing := tail.bound
    have lim := tail_limit tailEvents
    have status := status_limit signer
    simp only [ticks,budget]
    omega

end Discv5.RecordBuild.X86_64
