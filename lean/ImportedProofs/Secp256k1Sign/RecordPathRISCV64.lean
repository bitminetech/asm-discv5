import ImportedProofs.Secp256k1Sign.RecordFrontRISCV64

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

structure Public (i j : CPU) (x : Input) (sk sk' : Vector UInt8 32) : Prop where
  ptr : statePtr i = statePtr j
  sp : i.reg 2 = j.reg 2
  back : i.reg 1 = j.reg 1
  release : reference x sk = reference x sk'

def tailTick (l : LinkLayout) (tick : Nat) (events : List (List Access)) (signer : CPU) :=
  tick + events.length + (statusSites l (signer.reg 10)).length

def leaveTick (l : LinkLayout) (tick : Nat) : Option TailEvents → Nat
  | none => tick
  | some e => e.endTick l tick

structure Finish (layout : TranslatedMemory) (p : Placement) (l : LinkLayout)
    (i : CPU) (entered : RegisterMachine) (x : Input) (sk : Vector UInt8 32)
    (plan : Policy layout p) (tick : Nat) (signer : CPU) (m : RegisterMachine)
    (v : CPU) (out : RegisterMachine) (tail : Option TailEvents) : Prop where
  ran : ∃ last,
    RecordTail layout p l (statePtr i) (workPtr i) x sk i.mem i entered plan tick
      (afterSign signer) m v last tail ∧
    ReturnPath layout p l i entered x sk plan (leaveTick l tick tail) v last out
  writes : RecordWrite (statePtr i) (workPtr i) false (afterSign signer).mem v.mem

theorem SignRetired.finish {signer events}
    (retired : SignRetired layout p l (statePtr initial) initial entered x sk initial.mem plan tick
      m u c schedule events signer)
    (h : BeforeAssets layout p l initial entered) :
    ∃ v out tail, Finish layout p l initial entered x sk plan (tailTick l tick events signer)
      signer u v out tail := by
  obtain ⟨v,last,tail,run,ready,point,saved,writes⟩ :=
    retired.resume.tail retired.ready h.helpers h.separate plan (tailTick l tick events signer)
  obtain ⟨out,exit⟩ := point.return_path saved ready h.helpers.os h.restore plan
    (leaveTick l (tailTick l tick events signer) tail)
  exact ⟨v,out,tail,⟨last,run,exit⟩,writes⟩

theorem Finish.public {i j right env k signer signer' v v' out out' tail tail'}
    (one : Finish layout p l i entered x sk plan tick signer m v out tail)
    (two : Finish layout p l j right x sk' env k signer' u v' out' tail')
    (same : Public i j x sk sk')
    (status : (afterSign signer).reg 10 = (afterSign signer').reg 10) :
    tail.map TailEvents.observe = tail'.map TailEvents.observe ∧
    wrapperObservations v (exitBlock l) = wrapperObservations v' (exitBlock l) := by
  obtain ⟨_,ran,exit⟩ := one.ran
  obtain ⟨_,ran',exit'⟩ := two.ran
  have work : workPtr i = workPtr j := by rw [workPtr,workPtr,frameSP,frameSP,same.sp]
  rw [same.ptr,work] at ran
  exact ⟨ran.public ran' status same.release,exit.public exit' same.sp⟩

abbrev ContinuationEvents := FrontEvents × List (List Access) × List Access × Option TailEvents

def observeMore (h : ContinuationEvents) :=
  (h.1,h.2.1,h.2.2.1,h.2.2.2.map TailEvents.observe)

inductive Execution (layout : TranslatedMemory) (p : Placement) (l : LinkLayout)
    (i : CPU) (entered : RegisterMachine) (x : Input) (sk : Vector UInt8 32)
    {scope : BorrowScope} (schedule : MemorySchedule scope.protected) (plan : Policy layout p)
    (tick : Nat) : CPU → RegisterMachine → List RLPUInt.RISCV64.Access →
      List RoundEvents → Option ContinuationEvents → Prop where
  | decline {m v z trace fields out}
      (long : 233 < (payload x).length)
      (first : Prefix layout p l x sk i entered plan tick m v z trace fields)
      (exit : ReturnPath layout p l i entered x sk plan (contentTick l tick trace fields) v z out) :
      Execution layout p l i entered x sk schedule plan tick v out trace fields none
  | signed {e r s child c u events signer v out tail}
      (front : Front layout p l i entered x sk schedule plan tick e r s child c)
      (sign : SignRetired layout p l (statePtr i) i entered x sk i.mem plan (e.signTick l tick r)
        child u c schedule events signer)
      (done : Finish layout p l i entered x sk plan (tailTick l (e.signTick l tick r) events signer)
        signer u v out tail) :
      Execution layout p l i entered x sk schedule plan tick v out e.sequenceBytes e.fields
        (some (e,events,wrapperObservations signer (statusSites l (signer.reg 10)),tail))

theorem Execution.exit_path {v out trace fields more}
    (h : Execution layout p l initial entered x sk schedule plan tick v out trace fields more) :
    ∃ j last, ReturnPath layout p l initial entered x sk plan j v last out := by
  cases h with
  | decline _ _ exit => exact ⟨_,_,exit⟩
  | signed _ _ done =>
    obtain ⟨_,_,exit⟩ := done.ran
    exact ⟨_,_,exit⟩

end Discv5.RecordBuild.RISCV64
