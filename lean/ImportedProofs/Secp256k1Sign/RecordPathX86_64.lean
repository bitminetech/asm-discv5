import ImportedProofs.Secp256k1Sign.RecordFrontX86_64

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

structure Public (i j : Cpu) (x : Input) (sk sk' : Vector UInt8 32) : Prop where
  base : i.rip = j.rip
  ptr : statePtr i = statePtr j
  sp : i.regs.rsp = j.regs.rsp
  back : returnPC i = returnPC j
  release : reference x sk = reference x sk'

inductive Execution (l : LinkLayout) (link : HashLink) {scope : BorrowScope} (a : Authority)
    (i : Cpu) (x : Input) (sk : Vector UInt8 32)
    (env : Environment scope) (tick : Nat) :
    Cpu → List RLPUInt.X86_64.Access → List RoundEvents →
    Option (FrontEvents × List Event × List Event × Option TailEvents) → Prop where
  | decline {out trace history}
      (long : 233 < (payload x).length)
      (first : PayloadRun (uintAuth a) (bytesAuth a) l x sk i out trace history)
      (exit : ReturnPath i x sk out) :
      Execution l link a i x sk env tick out trace history none
  | signed {s t u v e c events signer out tailEvents}
      (front : Front l link scope a i x sk s t u v e c)
      (sign : Scheduled c env (tick + e.ticks) events signer)
      (resume : SignRetired i.rip (statePtr i) i x sk (byteView i.mem) signer)
      (tailRun : RecordTail (headerAuth a) (bytesAuth a) (copyAuth a) l i.rip (statePtr i) (workPtr i) x sk (byteView i.mem) (afterSign signer) out tailEvents)
      (writes : RecordWrite (statePtr i) (workPtr i) true (byteView (afterSign signer).mem) (byteView out.mem))
      (exit : ReturnPath i x sk out) :
      Execution l link a i x sk env tick out e.sequenceBytes e.fields
        (some (e,events,parentTrace (statusOps (signer.regs.rax)) signer,tailEvents))

variable {l : LinkLayout} {link : HashLink} {scope scope' : BorrowScope} {a b : Authority}
  {i j s t u v : Cpu} {x : Input} {sk sk' : Vector UInt8 32}
  {e : FrontEvents} {c : Nested false .linux (childPC l i.rip .sign)}
  {env : Environment scope} {tick : Nat}

theorem pair_across {base base' state state' : Address} {initial start s s' : Cpu}
    {m m' : Arm64.Memory} {c : Nested false .linux (childPC l base .sign)} {d : Nested false .linux (childPC l base' .sign)}
    (pc : base = base') (ptr : state = state')
    (a : AtSigner l base state initial x sk m s c scope)
    (b : AtSigner l base' state' start x sk' m' s' d scope')
    (left : Environment scope) (right : Environment scope')
    (tick j : Nat)
    (stack : workPtr initial = workPtr start) (release : (reference x sk).1 = (reference x sk').1) :
    ∃ t t' events, Scheduled c left tick events t ∧ Scheduled d right j events t' ∧
      SignRetired base state initial x sk m t ∧ SignRetired base' state' start x sk' m' t' ∧
      t.regs.rax = t'.regs.rax := by
  subst base' state'
  exact a.pair b left right tick j stack release

theorem Execution.exit_path {out trace history more}
    (h : Execution l link a i x sk env tick out trace history more) : ReturnPath i x sk out := by
  cases h with
  | decline _ _ exit => exact exit
  | signed _ _ _ _ _ exit => exact exit

theorem Public.work (h : Public i j x sk sk') : workPtr i = workPtr j := by
  rw [workPtr,workPtr,h.sp]

end Discv5.RecordBuild.X86_64
