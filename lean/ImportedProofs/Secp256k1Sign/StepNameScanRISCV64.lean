import ImportedProofs.Secp256k1Sign.StepNamedWalkRISCV64
import ImportedProofs.Secp256k1Sign.StepEventPairRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Zero.ARM64 (Within)
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : CPU}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Discv5.LogDistance.RISCV64 (Site)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}

variable {x y : CPU} {K L Q M R : Word → Prop} {j : Input} {xs ys : List Checkpoint}
  {a d : List (Option NameTrace)}

def NameScan (l : LinkLayout) (base : Word) (s t : CPU) (i : Input) (xs : List Checkpoint)
    (names : List (Option NameTrace)) :=
  if i.scratch < 65536 then t = testedScratch s ∧ xs = [] ∧ names = []
  else
    inScan base i.events (scanning s) 0 i.count ∧
    (scanning s).reg 22 = start (testedScratch s) ∧
    ∃ v, NamedWalk l base i.events (scanning s) 0 i.count v xs names ∧
      Run l base v (capacityOps base v) t ∧ xs.length ≤ i.count/16 + 1

theorem Inspection.names (h : Inspection l base s t i xs) :
    ∃ a, NameScan l base s t i xs a := by
  unfold Inspection at h
  unfold NameScan
  split at h
  next small => exact ⟨[],by rw [if_pos small]; exact ⟨h.1,h.2,rfl⟩⟩
  next room =>
    obtain ⟨first,addr,v,walk,last,len⟩ := h
    obtain ⟨a,log⟩ := walk.named
    exact ⟨a,by rw [if_neg room];exact ⟨first,addr,v,log,last,len⟩⟩

theorem NameScan.length (h : NameScan l base s t i xs a) : a.length = xs.length := by
  unfold NameScan at h
  split at h
  · rw [h.2.1,h.2.2]; rfl
  · obtain ⟨_,_,_,walk,_⟩ := h; exact walk.length

theorem NameScan.same (h : NameScan l base s t i xs a) (k : NameScan l base x y j ys d)
    (left : Survey P l base s t i) (right : Survey Q l base x y j)
    (pub : PublicCall s x i j) : a = d := by
  have c := pub.request
  unfold NameScan at h k
  rw [← c.scratch,← c.events,← c.count] at k
  split at h
  next small =>
    rw [if_pos small] at k
    exact h.2.2.trans k.2.2.symm
  next room =>
    rw [if_neg room] at k
    have enough := Nat.le_of_not_lt room
    obtain ⟨first,addr,_,walk,_⟩ := h
    obtain ⟨first',addr',_,other,_⟩ := k
    refine walk.same other first first' ?_ ?_
    · apply BitVec.eq_of_toNat_eq
      rw [← first.2.position,← first'.2.position,addr,addr',pub.offset enough]
    · rw [← (left.checked enough).stack,← (right.checked (by rwa [← c.scratch])).stack,
        left.stack,right.stack,pub.stack]

end Discv5.Step.RISCV64
