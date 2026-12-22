import ImportedProofs.Secp256k1Sign.StepStartFetchRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000


open Discv5.Reseed.RISCV64 (SamePermission WrapperFetchPermission)
open Discv5.LogDistance.RISCV64 (Site)
open Discv5.RecordBuild.Change (covers)
open Discv5.RecordChange.RISCV64 (projection)

variable {l : LinkLayout} {base : Word} {s t initial : CPU} {P : Word → Prop}
  {b : Stream} {p n total visits : Nat}

/-- The range and action header are only needed after the scratch check. -/
structure ScanInputs (P : Word → Prop) (l : LinkLayout) (base : Word)
    (s : CPU) (b : Stream) (total capacity : Nat) : Prop where
  stream : StreamStart b (testedScratch s) total
  text : covers P base (bytes l).length
  grant : ScanGrant P l base b (scanning s) total
  size : (actionSize (scanning s)).toNat = capacity
  keep : ∀ i < 8, P ((scanning s).reg 21 + BitVec.ofNat 64 i)

def PreflightRun (l : LinkLayout) (base : Word)
    (s : CPU) (b : Stream) (total : Nat) (out : CPU) :=
  Run l base s (prepare.map ordinary) (opened s) ∧
  Run l base (opened s) (scratchTest.map ordinary) (testedScratch s) ∧
  if (scratchSize (opened s)) < 65536 then out = testedScratch s
  else
    Run l base (testedScratch s) (rangeCode.map ordinary) (scanning s) ∧
    ∃ t visits, Traversal (stopped l base b) (continued l base b) (scanning s) 0 total t visits ∧
      Run l base t (capacityOps base t) out ∧ visits ≤ total/16+1

theorem Begin.checked (h : Begin l base s) {capacity : Nat}
    (g : 65536 ≤ (scratchSize (opened s)) → ScanInputs P l base s b total capacity) :
    ∃ out, PreflightRun l base s b total out ∧
      CapacityExit out base (preflight (scratchSize (opened s)) b total capacity) ∧
      (65536 ≤ (scratchSize (opened s)) → ScanFrame P (scanning s) out) := by
  obtain ⟨entry,test,_⟩ := h.fetch
  by_cases small : (scratchSize (opened s)) < 65536
  · refine ⟨testedScratch s,⟨entry,test,by rw [if_pos small]⟩,h.short small total capacity,?_⟩
    intro enough
    exact (Nat.not_le.mpr small enough).elim
  have space := Nat.le_of_not_lt small
  have a := g space
  obtain ⟨range,atLoop,zero,code⟩ := h.ready space a.stream
  obtain ⟨t,k,path,last,bound,frame,result⟩ :=
    a.grant.checked atLoop a.text code zero space a.keep
  rw [a.size] at result
  exact ⟨_,⟨entry,test,by rw [if_neg small]; exact ⟨range,t,k,path,last,bound⟩⟩,result,fun _ => frame⟩

end Discv5.Step.RISCV64
