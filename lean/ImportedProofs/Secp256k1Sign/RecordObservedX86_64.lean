import ImportedProofs.Secp256k1Sign.RecordClosingX86_64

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


abbrev WrapperTrace := OpeningEvents × Option (SiteTrace × Option (SiteTrace × Option StoreTrace))

inductive Observed (l : LinkLayout) (link : HashLink) {scope : BorrowScope} (a : Authority)
    (i : Cpu) (x : Input) (sk : Vector UInt8 32)
    (env : Environment scope) (tick : Nat) :
    Cpu → List RLPUInt.X86_64.Access → List RoundEvents →
    Option (FrontEvents × List Event × List Event × Option TailEvents) → WrapperTrace → Prop where
  | decline {out trace history seen}
      (long : 233 < (payload x).length)
      (first : PayloadRun (uintAuth a) (bytesAuth a) l x sk i out trace history)
      (start : Opening a l x sk i trace history out seen)
      (exit : ReturnPath i x sk out) :
      Observed l link a i x sk env tick out trace history none (seen,none)
  | signed {s t u v e c events signer out tailEvents seen storage}
      (front : Front l link scope a i x sk s t u v e c)
      (sign : Scheduled c env (tick + e.ticks) events signer)
      (resume : SignRetired i.rip (statePtr i) i x sk (byteView i.mem) signer)
      (tailRun : RecordTail (headerAuth a) (bytesAuth a) (copyAuth a) l i.rip (statePtr i) (workPtr i) x sk (byteView i.mem) (afterSign signer) out tailEvents)
      (start : Opening a l x sk i e.sequenceBytes e.fields s seen)
      (last : Closing (headerAuth a) (bytesAuth a) (copyAuth a) l i.rip (statePtr i) (workPtr i) x sk (byteView i.mem) (afterSign signer) out tailEvents storage)
      (writes : RecordWrite (statePtr i) (workPtr i) true (byteView (afterSign signer).mem) (byteView out.mem))
      (exit : ReturnPath i x sk out) :
      Observed l link a i x sk env tick out e.sequenceBytes e.fields
        (some (e,events,parentTrace (statusOps (signer.regs.rax)) signer,tailEvents))
        (seen,some (frontSites l s t u v,storage))

variable {l : LinkLayout} {link : HashLink} {scope scope' : BorrowScope} {a b : Authority}
  {i j s t u v : Cpu} {x : Input} {sk sk' : Vector UInt8 32}
  {e : FrontEvents} {c : Nested false .linux (childPC l i.rip .sign)}
  {env : Environment scope} {tick : Nat}

theorem Observed.execution {out trace history more obs}
    (h : Observed l link a i x sk env tick out trace history more obs) :
    Execution l link a i x sk env tick out trace history more := by
  cases h with
  | decline long first _ exit => exact .decline long first exit
  | signed front sign resume tail _ _ writes exit => exact .signed front sign resume tail writes exit

end Discv5.RecordBuild.X86_64
