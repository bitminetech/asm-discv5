import ImportedProofs.Secp256k1Sign.StepStartFetchARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000


open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {l : LinkLayout} {base : Word} {s t u initial : State} {P : Word → Prop}
  {b : Stream} {p n total visits : Nat}

/-- The range and action header are only needed after the scratch check. -/
structure ScanInputs (P : Word → Prop) (l : LinkLayout) (base : Word)
    (s : State) (b : Stream) (total capacity : Nat) : Prop where
  stream : StreamStart b (testedScratch s) total
  text : Protects P l base
  grant : ScanGrant P l base b (scanning s) total
  size : (actionSize (scanning s)).toNat = capacity
  keep : ∀ i < 8, P ((scanning s).readReg64 (.gpr 23) + BitVec.ofNat 64 i)
  read : (scanning s).mem.canRead ((scanning s).readReg64 (.gpr 23)) 8 = true

def PreflightRun (l : LinkLayout) (base : Word)
    (s : State) (b : Stream) (total : Nat) (out : State) :=
  Run l base s (decodedEvents prepare s) (opened s) ∧
  Run l base (opened s) (decodedEvents scratchTest (opened s)) (testedScratch s) ∧
  if (scratchSize (opened s)) < 65536 then out = testedScratch s
  else
    Run l base (testedScratch s) (decodedEvents rangeCode (testedScratch s)) (scanning s) ∧
    ∃ t visits, Traversal (stopped l base b) (continued l base b) (scanning s) 0 total t visits ∧
      Run l base t (decodedEvents (capacityOps base t) t) out ∧ visits ≤ total/16+1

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
  obtain ⟨range,atLoop,zero,live,code⟩ := h.ready space a.stream
  obtain ⟨t,k,path,last,bound,frame,result⟩ :=
    a.grant.checked atLoop a.text live code zero space a.keep a.read
  rw [a.size] at result
  exact ⟨_,⟨entry,test,by rw [if_neg small]; exact ⟨range,t,k,path,last,bound⟩⟩,result,fun _ => frame⟩

end Discv5.Step.ARM64
