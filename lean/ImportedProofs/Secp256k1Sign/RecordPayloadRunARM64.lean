import ImportedProofs.Secp256k1Sign.RecordSavedSignARM64
import ImportedProofs.Secp256k1Sign.RecordPublicARM64
import ImportedProofs.Secp256k1Sign.RecordLinkARM64

namespace Discv5.RecordBuild.ARM64
set_option maxRecDepth 42000
set_option maxHeartbeats 3500000
open Discv5.Baseline (Address)

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_outside)
open Discv5.Imported.Secp256k1LiftX.ARM64 (SaveAccess)

variable {l : LinkLayout} {s : State} {x : Input} {sk : Vector UInt8 32}

inductive PayloadRun (l : LinkLayout)
    (x : Input) (sk : Vector UInt8 32) (s : State) :
    State → List RLPUInt.ARM64.Access → List RoundEvents → Prop where
  | build {t events history u}
      (start : Started l x sk s)
      (entry : RLPUInt.ARM64.Entry (sequenceCall l s))
      (run : EncodedSequence x (sequenceCall l s) t events)
      (path : Rounds l s.pc (statePtr s) (workPtr s) x sk (beginLoop t) x.entries.length history u)
      (head : LoopHead s.pc (statePtr s) (workPtr s) x sk x.entries.length (payload x) u)
      (touched : LocalWrite (workPtr s) false (sequenceCall l s).mem (runDecoded payloadGuard u).mem)
      (result : Measured s.pc (statePtr s) (workPtr s) x sk s (runDecoded payloadGuard u))
      (saved : Saved s (runDecoded payloadGuard u)) :
      PayloadRun l x sk s (runDecoded payloadGuard u) events history

theorem Started.run_payload (a : Started l x sk s)
    (g : SeedGrant l s.pc (statePtr s) (workPtr s) (sequenceCall l s))
    (read : (frameMem s 96).canRead (statePtr s + 496) 8 = true) :
    ∃ out trace history, PayloadRun l x sk s out trace history := by
  obtain ⟨t,events,history,u,done,rounds,last,touched,result⟩ := a.payload g read
  have entry := g.entry a.reached.dst a.reached.stack
  exact ⟨_,events,history,.build a entry done rounds last touched result
    (a.saved.local_write touched)⟩

theorem PayloadRun.public {sk' s' u u' xs ys history history'}
    (one : PayloadRun l x sk s u xs history)
    (two : PayloadRun l x sk' s' u' ys history')
    (base : s.pc = s'.pc) (ptr : statePtr s = statePtr s') (sp : s.sp = s'.sp) :
    xs = ys ∧ history = history' := by
  have work : workPtr s = workPtr s' := by rw [workPtr,workPtr,sp]
  cases one with
  | build start entry run rounds _ _ _ _ =>
    cases two with
    | build start' entry' run' rounds' _ _ _ _ =>
      constructor
      · apply sequence_trace entry entry' _ run run'
        apply start.reached.same start'.reached base sp
        exact (start.reached.seq.symm.trans start.seq).trans (start'.reached.seq.symm.trans start'.seq).symm
      · rw [base,ptr,work] at rounds
        exact rounds.public rounds'

variable
  {u : State} {trace : List RLPUInt.ARM64.Access} {history : List RoundEvents}

theorem PayloadRun.outcome (run : PayloadRun l x sk s u trace history) :
    Measured s.pc (statePtr s) (workPtr s) x sk s u ∧ Saved s u ∧
    LocalWrite (workPtr s) false (sequenceCall l s).mem u.mem := by
  cases run with
  | build _ _ _ _ _ touched result saved => exact ⟨result,saved,touched⟩

theorem PayloadRun.reject (run : PayloadRun l x sk s u trace history) (tooBig : 233 < (payload x).length) :
    ExitPoint s.pc (statePtr s) (workPtr s) x sk s.mem u ∧ Saved s u :=
  ⟨ExitPoint.too_long run.outcome.1 tooBig,run.outcome.2.1⟩

end Discv5.RecordBuild.ARM64
