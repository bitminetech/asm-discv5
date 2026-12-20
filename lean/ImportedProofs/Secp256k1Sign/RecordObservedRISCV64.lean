import ImportedProofs.Secp256k1Sign.RecordClosingRISCV64

namespace Discv5.RecordBuild.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Baseline (Region)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)
open Discv5.Copy.RISCV64 (Placement codeRegion)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 42000
set_option maxHeartbeats 3000000

variable {layout : TranslatedMemory} {p : Placement} {l : LinkLayout} {state work : Addr}
    {initial s t : CPU} {entered m u : RegisterMachine} {x : Input} {kind : Envelope}
    {tick : Nat} {plan : Policy layout p}

open Crypto.Baseline (BorrowScope Authority)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Secp256k1.Sign.RISCV64 (linkedText)
open Discv5.IDSign.RISCV64 (Nested SignText)
attribute [local irreducible] reference signature wire

variable {sk sk' : Vector UInt8 32} {scope scope' : BorrowScope} {authority : Authority}
  {schedule : MemorySchedule scope.protected} {other : MemorySchedule scope'.protected}
  {c : Nested (linkedAddress l + relative l .sign)}

abbrev WrapperTrace := OpeningEvents × Option (SiteTrace × Option (SiteTrace × Option StoreTrace))

def InitialSites (layout : TranslatedMemory) (p : Placement) (l : LinkLayout)
    (i : CPU) (entered : RegisterMachine) (x : Input) (sk : Vector UInt8 32)
    (plan : Policy layout p) (tick : Nat) (e : FrontEvents) (r out : CPU)
    (child : RegisterMachine) (seen : OpeningEvents) (sites : SiteTrace) : Prop := ∃ m s a n u t v w z final,
    Prefix layout p l x sk i entered plan tick m s a e.sequenceBytes e.fields ∧
    Enclosed layout p l (statePtr i) (workPtr i) x sk i entered plan (e.start l tick)
      s a n u t e.header v w r e.body ∧
    Dispatch layout p l .digest plan (digestTick l (e.start l tick) e.header e.body) r (slice l 45 5)
      (resumeAt plan (appendTick l (e.start l tick) e.header) e.body w) z ∧
    Ready layout p l i entered (digestCall l r) z ∧
    HashRun layout p l (statePtr i) (workPtr i) x r z plan
      (hashTick l (e.start l tick) e.header e.body) final out e.digest ∧
    Dispatch layout p l .sign plan (dispatchTick l (e.start l tick) e.header e.body r)
      out (slice l 51 3) final child ∧
    Opening layout p l x sk i entered m plan (sequenceTick l tick) e.sequenceBytes e.fields s a seen ∧
    sites = frontSites l s t r out

def LastSites (layout : TranslatedMemory) (p : Placement) (l : LinkLayout)
    (i : CPU) (entered : RegisterMachine) (x : Input) (sk : Vector UInt8 32)
    (plan : Policy layout p) (tick : Nat) (signer : CPU) (m : RegisterMachine)
    (v : CPU) (out : RegisterMachine) (tail : Option TailEvents) (storage : Option (SiteTrace × Option StoreTrace)) : Prop := ∃ last,
    Closing layout p l (statePtr i) (workPtr i) x sk i.mem i entered plan tick
      (afterSign signer) m v last tail storage ∧
    ReturnPath layout p l i entered x sk plan (leaveTick l tick tail) v last out

inductive Observed (layout : TranslatedMemory) (p : Placement) (l : LinkLayout)
    (i : CPU) (entered : RegisterMachine) (x : Input) (sk : Vector UInt8 32)
    {scope : BorrowScope} (schedule : MemorySchedule scope.protected) (plan : Policy layout p)
    (tick : Nat) : CPU → RegisterMachine → List RLPUInt.RISCV64.Access →
      List RoundEvents → Option ContinuationEvents → WrapperTrace → Prop where
  | decline {m v z trace fields out seen}
      (long : 233 < (payload x).length)
      (first : Prefix layout p l x sk i entered plan tick m v z trace fields)
      (start : Opening layout p l x sk i entered m plan (sequenceTick l tick) trace fields v z seen)
      (exit : ReturnPath layout p l i entered x sk plan (contentTick l tick trace fields) v z out) :
      Observed layout p l i entered x sk schedule plan tick v out trace fields none (seen,none)
  | signed {e r s child c u events signer v out tail seen sites storage}
      (front : Front layout p l i entered x sk schedule plan tick e r s child c)
      (sign : SignRetired layout p l (statePtr i) i entered x sk i.mem plan (e.signTick l tick r)
        child u c schedule events signer)
      (done : Finish layout p l i entered x sk plan (tailTick l (e.signTick l tick r) events signer)
        signer u v out tail)
      (start : InitialSites layout p l i entered x sk plan tick e r s child seen sites)
      (last : LastSites layout p l i entered x sk plan (tailTick l (e.signTick l tick r) events signer)
        signer u v out tail storage) :
      Observed layout p l i entered x sk schedule plan tick v out e.sequenceBytes e.fields
        (some (e,events,wrapperObservations signer (statusSites l (signer.reg 10)),tail))
        (seen,some (sites,storage))

theorem Observed.execution {v out trace fields more obs}
    (h : Observed layout p l initial entered x sk schedule plan tick v out trace fields more obs) :
    Execution layout p l initial entered x sk schedule plan tick v out trace fields more := by
  cases h with
  | decline long first _ exit => exact .decline long first exit
  | signed front sign done _ _ => exact .signed front sign done

end Discv5.RecordBuild.RISCV64
