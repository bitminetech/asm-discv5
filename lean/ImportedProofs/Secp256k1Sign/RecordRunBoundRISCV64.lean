import ImportedProofs.Secp256k1Sign.RecordFrontBoundRISCV64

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

open Crypto.Secp256k1.Sign.RISCV64 (instructionBudget)

theorem status_limit (l : LinkLayout) (rc : Addr) : (statusSites l rc).length ≤ 4 := by
  rw [statusSites]
  split <;> cases l <;> decide +kernel

theorem suffix_lengths (l : LinkLayout) :
    (listBlock l .record).length = 3 ∧ (slice l 63 2).length = 2 ∧
    (bodyBlock l .record).length = 2 ∧ (slice l 69 5).length = 5 ∧
    (slice l 74 3).length = 3 ∧ (slice l 78 1).length = 1 := by
  cases l <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem tail_limit (l : LinkLayout) (tick : Nat) (tail : Option TailEvents) :
    leaveTick l tick tail ≤ tick + tailCalls tail + 20 := by
  obtain ⟨h1,s1,b1,g1,p1,z1⟩ := suffix_lengths l
  cases tail with
  | none => simp [leaveTick,tailCalls]
  | some e =>
    simp only [leaveTick,TailEvents.endTick,tailCalls,payloadTick,sigTick,sigSetup,headTick,
      bodyTick,copyTick,storeTick,h1,s1,b1,g1,p1,z1]
    split <;> omega

noncomputable def budget (l : LinkLayout) (x : Input) :=
  frontBudget l x + instructionBudget (linkedAddress l + relative l .sign) +
    4 + 20 + 4336 + (exitBlock l).length

theorem Execution.bound {v out trace fields more}
    (h : Execution layout p l initial entered x sk schedule plan tick v out trace fields more) :
    ∃ j last, ReturnPath layout p l initial entered x sk plan j v last out ∧
      j + (exitBlock l).length ≤ tick + budget l x := by
  cases h with
  | decline _ first exit =>
    obtain ⟨pref,_,rounds⟩ := first.run.bound
    refine ⟨_,_,exit,?_⟩
    simp only [contentTick,sequenceTick,roundTicks,(prefix_lengths l).1,budget,frontBudget]
    omega
  | @signed e r _ _ _ _ events signer _ _ tail front sign done =>
    obtain ⟨_,run,exit⟩ := done.ran
    have pref := front.bound
    have signed := sign.run.2.2.2.1
    have trailing := run.bound
    have lim := tail_limit l (tailTick l (e.signTick l tick r) events signer) tail
    have status := status_limit l (signer.reg 10)
    refine ⟨_,_,exit,?_⟩
    unfold budget
    unfold tailTick at lim ⊢
    omega

end Discv5.RecordBuild.RISCV64
