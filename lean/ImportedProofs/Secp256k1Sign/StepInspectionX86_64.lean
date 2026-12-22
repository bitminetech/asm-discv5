import ImportedProofs.Secp256k1Sign.StepValidationX86_64
import ImportedProofs.Secp256k1Sign.StepOriginsX86_64

namespace Discv5.Step.X86_64

open X86
open Zero.ARM64 (Within)
open Crypto.X86_64 (byteView byteView_read byteView_read64)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : Cpu}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word} {A : Crypto.Baseline.Authority}

variable {x y : Cpu} {K L : Word → Prop} {j : Input} {xs ys : List Checkpoint}

def Inspection (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word) (s t : Cpu) (i : Input) (xs : List Checkpoint) :=
  if i.scratch < 65536 then t = testedScratch s ∧ xs = []
  else
    inScan base i.events (scanning s) 0 i.count ∧
    position (scanning s) = start (testedScratch s) ∧
    ∃ v, Validation l A.executable base i.events (scanning s) 0 i.count v xs ∧
      Run l A.executable base v (capacityOps base v) t ∧ xs.length ≤ i.count/16 + 1

theorem Survey.inspect (h : Survey P l A base s t i) (a : Permit P L K l A base s i) :
    ∃ xs, Inspection l A base s t i xs := by
  obtain ⟨_,path⟩ := h.run
  have size := a.survey.size
  unfold scratchBytes at size
  rw [size] at path
  unfold Inspection
  split at path
  next small => exact ⟨[],by rw [if_pos small]; exact ⟨path,rfl⟩⟩
  next room =>
    have space := Nat.le_of_not_lt room
    have grant := a.survey.scan space
    have startAt := (a.entry.ready (by rwa [size]) grant.data grant.stream).2.1
    obtain ⟨_,v,_,walk,last,bound⟩ := path
    obtain ⟨xs,log,len⟩ := record_validation walk
    refine ⟨xs,?_⟩
    rw [if_neg room]
    refine ⟨startAt,?_,v,log,last,?_⟩
    · have r : Range (testedScratch s) (scanning s) := range_effect _ a.entry.fetch.2.2.2.1
      rw [position,r.args]; rfl
    · rwa [len]

theorem Inspection.same (h : Inspection l A base s t i xs)
    (k : Inspection l A base x y j ys) (pub : SameRequest i j)
    (offset : 65536 ≤ i.scratch → start (testedScratch s) = start (testedScratch x)) :
    xs = ys := by
  unfold Inspection at h k
  rw [← pub.scratch,← pub.events,← pub.count] at k
  split at h
  next small =>
    rw [if_pos small] at k
    exact h.2.trans k.2.symm
  next big =>
    rw [if_neg big] at k
    obtain ⟨left,first,_,path,_⟩ := h
    obtain ⟨right,second,_,other,_⟩ := k
    apply (path.same other left right ?_).1
    apply BitVec.eq_of_toNat_eq
    rw [← left.2.position,← right.2.position,first,second,offset (Nat.le_of_not_lt big)]

end Discv5.Step.X86_64
