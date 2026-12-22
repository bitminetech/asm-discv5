import ImportedProofs.Secp256k1Sign.StepStartFetchX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000


open Crypto.Poly1305.X86_64 (DataGrants)
open Discv5.RecordBuild.Change (covers)

variable {l : LinkLayout} {base : Word} {s t : Cpu} {P exec : Word → Prop}
  {initial : Cpu} {b : Stream} {p n total visits : Nat}
variable {A : Crypto.Baseline.Authority}

/-- The range and action header are only needed after the scratch check. -/
structure ScanInputs (P : Word → Prop) (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word)
    (s : Cpu) (b : Stream) (total capacity : Nat) : Prop where
  stream : StreamStart b (testedScratch s) total
  text : covers P base (bytes l).length
  grant : ScanGrant P l base b (scanning s) total
  size : (actionSize (scanning s)).toNat = capacity
  keep : ∀ i < 8, P ((scanning s).regs.r14 + BitVec.ofNat 64 i)
  data : DataGrants A rangeCode (testedScratch s)

def PreflightRun (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word)
    (s : Cpu) (b : Stream) (total : Nat) (out : Cpu) :=
  (∃ tr, Replay A s (prepare ++ scratchTest) tr (testedScratch s)) ∧
  if (scratchSize (opened s)).toNat < 65536 then out = testedScratch s
  else
    (∃ tr, Replay A (testedScratch s) rangeCode tr (scanning s)) ∧
    ∃ t visits, Traversal (stopped l A.executable base b) (continued l A.executable base b) (scanning s) 0 total t visits ∧
      Run l A.executable base t (capacityOps base t) out ∧ visits ≤ total/16+1

theorem Begin.checked (h : Begin l A base s) {capacity : Nat}
    (g : 65536 ≤ (scratchSize (opened s)).toNat → ScanInputs P l A base s b total capacity) :
    ∃ out, PreflightRun l A base s b total out ∧
      CapacityExit out base (preflight (scratchSize (opened s)).toNat b total capacity) ∧
      (65536 ≤ (scratchSize (opened s)).toNat → ScanFrame P (scanning s) out) := by
  obtain ⟨entry,_⟩ := h.fetch
  by_cases small : (scratchSize (opened s)).toNat < 65536
  · refine ⟨testedScratch s,⟨entry,by rw [if_pos small]⟩,h.short small total capacity,?_⟩
    intro enough
    exact (Nat.not_le.mpr small enough).elim
  have space := Nat.le_of_not_lt small
  have a := g space
  obtain ⟨range,atLoop,zero,code⟩ := h.ready space a.data a.stream
  obtain ⟨t,k,path,last,bound,frame,result⟩ :=
    a.grant.checked atLoop a.text code zero space a.keep h.bad
  rw [a.size] at result
  exact ⟨_,⟨entry,by rw [if_neg small]; exact ⟨range,t,k,path,last,bound⟩⟩,result,fun _ => frame⟩

end Discv5.Step.X86_64
