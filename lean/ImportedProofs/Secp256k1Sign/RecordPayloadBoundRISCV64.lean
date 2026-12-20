import ImportedProofs.Secp256k1Sign.RecordRunRISCV64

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


theorem PayloadRun.bound {sk v z trace history}
    (h : PayloadRun layout p l x sk initial entered m plan tick v z trace history) :
    trace.length ≤ 74 ∧ history.length = x.entries.length ∧
    (history.map RoundEvents.ticks).sum ≤ 732 * x.entries.length := by
  cases h with
  | build _ _ run _ _ _ _ _ path _ _ _ _ _ _ =>
    exact ⟨run.bound,path.bound.1,path.bound.2.1⟩

theorem Enclosed.bound {sk n v w r xs ys}
    (h : Enclosed layout p l state work x sk initial entered plan tick s m n u t xs v w r ys) :
    xs.length ≤ 74 ∧ ys.length ≤ 1633 := by
  refine ⟨h.header.done.bound,?_⟩
  have small := h.small
  have steps := h.body.transfer.steps
  omega

end Discv5.RecordBuild.RISCV64
