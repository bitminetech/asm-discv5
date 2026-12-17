import ImportedProofs.Discv5RequestStart.Changes

namespace Discv5.RequestStart
open RequestDispatch
open SendMessage (Layout Word Input)
open Arm64 (Memory)
open PacketEncode (SameBytes Bytes)

set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

def Classified (l : Layout) (code : Word → Prop) (j : Fin 32) (v : Word) (m n : Memory) :=
  ∃ r s t, Patch l code m r j 124 1 1 ∧ Patch l code r s j 125 1 v ∧
    Patch l code s t j 126 1 (v >>> 8) ∧ Patch l code t n j 127 1 (v >>> 16)

def Distances (l : Layout) (code : Word → Prop) (j : Fin 32) (count dist : Word) (m n : Memory) :=
  ∃ r s, Patch l code m r j 136 1 count ∧ Patch l code r s j 140 4 dist ∧
    Patch l code s n j 144 2 (dist >>> 32)

variable {l : Layout} {i : Input} {code : Word → Prop} {m n : Memory} {j : Fin 32} {v c : Word}

theorem Classified.result (h : Classified l code j v m n) (g : Space l i code) :
    Edit l code (record l j.val) m n ∧
    n.read8 (cell l j 124) = 1 ∧ n.read8 (cell l j 125) = v.setWidth 8 ∧
    n.read8 (cell l j 126) = v.extractLsb' 8 8 ∧ n.read8 (cell l j 127) = v.extractLsb' 16 8 ∧
    ∀ k, k < 152 → k < 124 ∨ 128 ≤ k → n.read8 (cell l j k) = m.read8 (cell l j k) := by
  obtain ⟨r,s,t,a,b,d,e⟩ := h
  have change := (a.change g (by decide) (by decide)).trans
    ((b.change g (by decide) (by decide)).trans ((d.change g (by decide) (by decide)).trans
      (e.change g (by decide) (by decide))))
  refine ⟨change,?_,?_,?_,e.single,?_⟩
  · rw [e.keep g (k := 124) (by decide) (by decide) (by decide),d.keep g (k := 124) (by decide) (by decide) (by decide),
      b.keep g (k := 124) (by decide) (by decide) (by decide)]
    exact a.single
  · rw [e.keep g (k := 125) (by decide) (by decide) (by decide),d.keep g (k := 125) (by decide) (by decide) (by decide)]
    exact b.single
  · rw [e.keep g (k := 126) (by decide) (by decide) (by decide)]
    exact d.single
  · intro k hk away
    rw [e.keep g hk (by decide) (by omega),d.keep g hk (by decide) (by omega),
      b.keep g hk (by decide) (by omega),a.keep g hk (by decide) (by omega)]

theorem Distances.result (h : Distances l code j c v m n) (g : Space l i code) :
    Edit l code (record l j.val) m n ∧ n.read8 (cell l j 136) = c.setWidth 8 ∧
    (∀ k < 6, n.read8 (cell l j (140+k)) = v.extractLsb' (8*k) 8) ∧
    ∀ k, k < 152 → k < 136 ∨ 137 ≤ k ∧ k < 140 ∨ 146 ≤ k →
      n.read8 (cell l j k) = m.read8 (cell l j k) := by
  obtain ⟨r,s,a,b,d⟩ := h
  have change := (a.change g (by decide) (by decide)).trans
    ((b.change g (by decide) (by decide)).trans (d.change g (by decide) (by decide)))
  refine ⟨change,?_,?_,?_⟩
  · rw [d.keep g (k := 136) (by decide) (by decide) (by decide),b.keep g (k := 136) (by decide) (by decide) (by decide)]
    exact a.single
  · intro k hk
    by_cases low : k < 4
    · rw [d.keep g (by omega) (by decide) (by omega),b.value (by omega) (by omega),Nat.add_sub_cancel_left]
    · rw [d.value (by omega) (by omega)]
      apply BitVec.eq_of_getLsbD_eq
      intro z hz
      simp [hz]
      congr 1
      omega
  · intro k hk away
    rw [d.keep g hk (by decide) (by omega),b.keep g hk (by decide) (by omega),
      a.keep g hk (by decide) (by omega)]

end Discv5.RequestStart
