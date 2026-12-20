import ImportedProofs.Secp256k1Sign.RecordPlatformRISCV64

import ImportedProofs.Secp256k1Sign.RecordOutcome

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

variable {i j : CPU} {right : RegisterMachine} {auth' : Authority}

theorem Observed.guarantees {v out seqBytes fields more obs}
    (entry : Resources layout p l i entered x sk schedule authority)
    (h : Observed layout p l i entered x sk schedule plan tick v out seqBytes fields more obs) :
    PublicationResult i.mem (exitState v).mem (statePtr i) ((exitState v).reg 10) x sk ∧
    (VirtualState layout out (exitState v) ∧ WrapperReturnABI i (exitState v) ∧
      SystemRegistersAgree entered out ∧ RAMFrame p.ordinary entered out ∧
      Discv5.Reseed.RISCV64.NativeEffects entered out) ∧
    (∀ q, scope.protected q → ¬footprint (statePtr i) (workPtr i) q →
      (exitState v).mem.cells q = i.mem.cells q) ∧
    (∃ j last, ReturnPath layout p l i entered x sk plan j v last out ∧
      j + (exitBlock l).length ≤ tick + budget l x) := by
  have run := h.execution
  obtain ⟨_,_,exit⟩ := run.exit_path
  exact ⟨exit.result.published entry.data.valid,run.platform,run.frame entry.boundary.room,run.bound⟩

theorem Resources.witness (entry : Resources layout p l i entered x sk schedule authority)
    (plan : Policy layout p) (tick : Nat) :
    ∃ v out seqBytes fields more obs, Observed layout p l i entered x sk schedule plan tick v out seqBytes fields more obs := by
  obtain ⟨v,_,out,_,seqBytes,fields,more,_,obs,run,_,_,_⟩ :=
    entry.observed entry plan plan tick tick ⟨rfl,rfl,rfl,rfl⟩
  exact ⟨v,out,seqBytes,fields,more,obs,run⟩

end Discv5.RecordBuild.RISCV64
