import ImportedProofs.Secp256k1Sign.RecordFrontARM64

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

structure Public (i j : State) (x : Input) (sk sk' : Vector UInt8 32) : Prop where
  base : i.pc = j.pc
  ptr : statePtr i = statePtr j
  sp : i.sp = j.sp
  back : i.readReg64 .lr = j.readReg64 .lr
  release : reference x sk = reference x sk'

inductive Execution (l : LinkLayout) (link : HashLink) {scope : BorrowScope} (a : Authority)
    (fpcr : BitVec 32) (i : State) (x : Input) (sk : Vector UInt8 32)
    (env : BorrowEnvironment scope (fun _ => True)) (tick : Nat) :
    State → List RLPUInt.ARM64.Access → List RoundEvents →
    Option (FrontEvents × List InstructionObservation × List InstructionObservation × Option TailEvents) → Prop where
  | decline {out trace history}
      (long : 233 < (payload x).length)
      (first : PayloadRun l x sk i out trace history)
      (exit : ReturnPath i x sk out) :
      Execution l link a fpcr i x sk env tick out trace history none
  | signed {s t u v e c actual events signer out tailEvents}
      (front : Front l link scope a fpcr i x sk s t u v e c)
      (cpu : CPUProjection c.cpu = CPUProjection actual)
      (cells : SameCellsOn scope.protected c.cpu.mem actual.mem)
      (sign : Scheduled c env (tick + e.ticks) actual events signer)
      (resume : SignRetired i.pc (statePtr i) i x sk i.mem signer)
      (tailRun : RecordTail l i.pc (statePtr i) (workPtr i) x sk i.mem (afterSign signer) out tailEvents)
      (writes : RecordWrite (statePtr i) (workPtr i) false (afterSign signer).mem out.mem)
      (exit : ReturnPath i x sk out) :
      Execution l link a fpcr i x sk env tick out e.sequenceBytes e.fields
        (some (e,events,decodedEvents (statusOps (signer.readReg64 .x0)) signer,tailEvents))

variable {l : LinkLayout} {link : HashLink} {scope scope' : BorrowScope} {a b : Authority}
  {i j s t u v : State} {x : Input} {sk sk' : Vector UInt8 32} {fpcr fpcr' : BitVec 32}
  {e : FrontEvents} {c : Nested false .linux (target l i.pc .sign)}
  {env : BorrowEnvironment scope (fun _ => True)} {tick : Nat}

theorem pair_across {base base' state state' : Address} {initial start s s' : State}
    {m m' : Memory} {c : Nested false .linux (target l base .sign)} {d : Nested false .linux (target l base' .sign)}
    (pc : base = base') (ptr : state = state')
    (a : AtSigner l base state initial x sk m s c scope)
    (b : AtSigner l base' state' start x sk' m' s' d scope')
    (left : BorrowEnvironment scope (fun _ => True)) (right : BorrowEnvironment scope' (fun _ => True))
    (tick j : Nat) {first second : State}
    (oneCPU : CPUProjection c.cpu = CPUProjection first)
    (oneCells : SameCellsOn scope.protected c.cpu.mem first.mem)
    (twoCPU : CPUProjection d.cpu = CPUProjection second)
    (twoCells : SameCellsOn scope'.protected d.cpu.mem second.mem)
    (stack : workPtr initial = workPtr start) (release : (reference x sk).1 = (reference x sk').1) :
    ∃ t t' events, Scheduled c left tick first events t ∧ Scheduled d right j second events t' ∧
      OutputRights c.cpu t ∧ OutputRights d.cpu t' ∧
      SignRetired base state initial x sk m t ∧ SignRetired base' state' start x sk' m' t' ∧
      t.readReg64 .x0 = t'.readReg64 .x0 := by
  subst base' state'
  exact a.readable_pair b left right tick j oneCPU oneCells twoCPU twoCells stack release

theorem Execution.exit_path {out trace history more}
    (h : Execution l link a fpcr i x sk env tick out trace history more) : ReturnPath i x sk out := by
  cases h with
  | decline _ _ exit => exact exit
  | signed _ _ _ _ _ _ _ exit => exact exit

theorem Public.work (h : Public i j x sk sk') : workPtr i = workPtr j := by
  rw [workPtr,workPtr,h.sp]

end Discv5.RecordBuild.ARM64
