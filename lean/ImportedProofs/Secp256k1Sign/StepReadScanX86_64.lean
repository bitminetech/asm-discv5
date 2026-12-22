import ImportedProofs.Secp256k1Sign.StepReadSpanX86_64
import ImportedProofs.Secp256k1Sign.StepNameScanX86_64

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

variable {x y : Cpu} {K L Q M R : Word → Prop} {j : Input} {xs ys : List Checkpoint}
  {a d : List ReadRows}

def ReadScan (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word) (s t : Cpu) (i : Input) (xs : List Checkpoint)
    (rows : List ReadRows) :=
  if i.scratch < 65536 then t = testedScratch s ∧ xs = [] ∧ rows = []
  else
    inScan base i.events (scanning s) 0 i.count ∧
    position (scanning s) = start (testedScratch s) ∧
    ∃ v, ReadWalk l A.executable base i.events (scanning s) 0 i.count v xs rows ∧
      Run l A.executable base v (capacityOps base v) t ∧ xs.length ≤ i.count/16 + 1

theorem Inspection.reads (h : Inspection l A base s t i xs) :
    ∃ a, ReadScan l A base s t i xs a := by
  unfold Inspection at h
  unfold ReadScan
  split at h
  next small => exact ⟨[],by rw [if_pos small]; exact ⟨h.1,h.2,rfl⟩⟩
  next room =>
    obtain ⟨first,addr,v,walk,last,len⟩ := h
    obtain ⟨a,log⟩ := walk.reads
    exact ⟨a,by rw [if_neg room];exact ⟨first,addr,v,log,last,len⟩⟩


theorem ReadScan.lengths (h : ReadScan l A base s t i xs a) :
    a.map List.length = xs.map (fun c => c.instructions.length) := by
  unfold ReadScan at h
  split at h
  · rw [h.2.1,h.2.2]; rfl
  · obtain ⟨_,_,_,walk,_⟩ := h; exact walk.lengths

theorem ReadScan.inside (h : ReadScan l A base s t i xs a) :
    ∀ rows ∈ a, ∀ d ∈ rows,
      ValidRead (scanning s).regs.rsp (start (testedScratch s)) i.count d := by
  unfold ReadScan at h
  split at h
  · rw [h.2.2]; simp
  · obtain ⟨first,addr,_,walk,_⟩ := h
    rw [← addr]
    exact walk.inside first

theorem ReadScan.same (h : ReadScan l A base s t i xs a) (k : ReadScan l A base x y j ys d)
    (left : Survey P l A base s t i) (right : Survey Q l A base x y j)
    (pub : PublicCall s x i j) : a = d := by
  have c := pub.request
  unfold ReadScan at h k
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

end Discv5.Step.X86_64
