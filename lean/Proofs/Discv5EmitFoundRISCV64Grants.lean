import Proofs.Discv5EmitFoundRISCV64Deterministic

namespace Discv5.EmitFound.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site Encoding granulesAt)
open Discv5.Bucket.RISCV64 (Placement Access observe)

set_option Elab.async false
set_option maxRecDepth 7000

def Granted (p : Placement) (s : Machine) (base : Address) (e : Access) : Prop :=
  (∀ g ∈ e.granules, ∀ i < g.2, let a := g.1 + BitVec.ofNat 64 i
    (callerCode base).Contains a ∧ p.executable a) ∧
  (∀ a n, e.read = some (a, n) → ∀ i < n, let addr := a + BitVec.ofNat 64 i
    CanRead p s addr ∧ p.readable addr) ∧
  ∀ a n, e.write = some (a, n) → ∀ i < n, let addr := a + BitVec.ofNat 64 i
    CanWrite p s addr ∧ p.writable addr ∧ p.ordinary (p.physical addr)

private theorem fetch_granted {p : Placement} {s : Machine} {actual : Nat} {base : Address} {site : Site}
    (entry : Entry p actual s base) (member : site ∈ sites) (g : Address × Nat)
    (seen : g ∈ granulesAt (base + BitVec.ofNat 64 site.offset) site.encoding) (i : Nat) (fit : i < g.2) :
    let a := g.1 + BitVec.ofNat 64 i
    (callerCode base).Contains a ∧ p.executable a := by
  dsimp only
  let pc := base + BitVec.ofNat 64 site.offset
  obtain ⟨_, bound, geometry⟩ := geometry member
  change site.offset + 2 ≤ 134 at bound
  have valid := entry.callerValid
  change base.toNat + 136 ≤ 2^64 at valid
  have pcNat : pc.toNat = base.toNat + site.offset := by
    simp only [pc, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show site.offset < 2^64 by omega),
      Nat.mod_eq_of_lt (show base.toNat + site.offset < 2^64 by omega)]
  change g ∈ granulesAt pc site.encoding at seen
  have owned : (callerCode base).Contains (g.1 + BitVec.ofNat 64 i) := by
    unfold granulesAt at seen
    split at seen
    · rename_i aligned
      have offAlign : site.offset % 4 = 0 := by
        have baseAlign := entry.alignment
        rw [word_aligned_of_toNat, pcNat] at aligned
        have pcAlign := of_decide_eq_true aligned
        omega
      rw [List.mem_singleton] at seen
      subst g
      exact body_span entry.callerValid (geometry (.inl offAlign)) i fit
    · cases same : site.encoding <;> rw [same] at seen
      · rw [List.mem_singleton] at seen
        subst g
        exact body_span entry.callerValid (by omega) i fit
      · have width : site.encoding.width = 4 := by rw [same]; rfl
        have padded := geometry (.inr width)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
        rcases seen with rfl | rfl
        · exact body_span entry.callerValid (by omega) i fit
        · rw [BitVec.add_assoc, show 2#64 = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_add]
          exact body_span entry.callerValid padded (2 + i) (by change i < 2 at fit; omega)
  exact ⟨owned, entry.platform.executable _ (.inl owned)⟩

private theorem event_granted {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (i : Fin 52) (addr : Address)
    (reads : ∀ a n, (observe 0 (siteAt i) addr).read = some (a, n) → ∀ j < n, CanRead p s (a + BitVec.ofNat 64 j))
    (writes : ∀ a n, (observe 0 (siteAt i) addr).write = some (a, n) → ∀ j < n, CanWrite p s (a + BitVec.ofNat 64 j)) :
    Granted p s base (event base i addr) := by
  refine ⟨fetch_granted entry (site_mem i), ?_, ?_⟩
  · intro a n hit j jFits
    have permit := reads a n hit j jFits
    exact ⟨permit, entry.platform.readable _ permit⟩
  · intro a n hit j jFits
    have permit := writes a n hit j jFits
    exact ⟨permit, entry.platform.writable _ permit, entry.platform.normal _ permit⟩

theorem plain_granted {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (i : Fin 52) (read : (observe 0 (siteAt i) 0).read = none)
    (write : (observe 0 (siteAt i) 0).write = none) : Granted p s base (event base i) := by
  apply event_granted entry i
  · intro _ _ h
    rw [read] at h
    cases h
  · intro _ _ h
    rw [write] at h
    cases h

private theorem store_granted {p : Placement} {s : Machine} {actual : Nat} {base a : Address}
    (entry : Entry p actual s base) (i : Fin 52) (read : (observe 0 (siteAt i) a).read = none)
    (write : (observe 0 (siteAt i) a).write = some (a, 8))
    (loan : ∀ j < 8, CanWrite p s (a + BitVec.ofNat 64 j)) : Granted p s base (event base i a) := by
  apply event_granted entry i
  · intro _ _ h
    rw [read] at h
    cases h
  · intro _ _ h
    rw [write] at h
    cases h
    exact loan

private theorem load_granted {p : Placement} {s : Machine} {actual : Nat} {base a : Address}
    (entry : Entry p actual s base) (i : Fin 52) (read : (observe 0 (siteAt i) a).read = some (a, 8))
    (write : (observe 0 (siteAt i) a).write = none)
    (loan : ∀ j < 8, CanRead p s (a + BitVec.ofNat 64 j)) : Granted p s base (event base i a) := by
  apply event_granted entry i
  · intro _ _ h
    rw [read] at h
    cases h
    exact loan
  · intro _ _ h
    rw [write] at h
    cases h

private theorem spills_granted {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (n : Nat) (fit : n ≤ 13) :
    ∀ e ∈ spillsTrace s base n fit, Granted p s base e := by
  induction n with
  | zero =>
    intro e seen
    change e ∈ [event base 0] at seen
    rw [List.mem_singleton] at seen
    subst e
    exact plain_granted entry 0 rfl rfl
  | succ n ih =>
    intro e seen
    rw [spillsTrace, List.mem_append, List.mem_singleton] at seen
    rcases seen with before | rfl
    · exact ih (by omega) e before
    · let i : Fin 52 := ⟨n+1, by omega⟩
      obtain ⟨_, _, op⟩ := spill_opcode n (by omega) i rfl
      exact store_granted entry i (by simp [observe, op]) (by simp [observe, op])
        (fun j hj => .inl (.inl ((spill_slot entry n (by omega)).1 j hj)))

theorem entry_grants {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) : ∀ e ∈ enterActionTrace s base, Granted p s base e := by
  intro e seen
  simp only [enterActionTrace, prepareTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with (spills | (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)) | rfl
  · exact spills_granted entry 13 (by decide) e spills
  · exact plain_granted entry 14 rfl rfl
  · exact plain_granted entry 15 rfl rfl
  · exact plain_granted entry 16 rfl rfl
  · exact plain_granted entry 17 rfl rfl
  · exact load_granted entry 18 rfl rfl (fun i hi => .inl (.inr (.inr (.inl ((length_span entry) i hi)))))
  · exact plain_granted entry 19 rfl rfl
  · exact plain_granted entry 20 rfl rfl
  · exact plain_granted entry 21 rfl rfl
  · exact plain_granted entry 22 rfl rfl

theorem identifier_grants {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (fits : Fits p s) : ∀ e ∈ idTrace p s base, Granted p s base e := by
  intro e seen
  simp only [idTrace, List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact plain_granted entry 23 rfl rfl
  · exact plain_granted entry 24 rfl rfl
  · exact store_granted entry 25 rfl rfl (fun i hi => .inr (action_in_buffer entry fits (.inl ((length_slot entry fits).1 i hi))))
  · exact plain_granted entry 26 rfl rfl
  · exact plain_granted entry 27 rfl rfl
  · exact plain_granted entry 28 rfl rfl
  · exact plain_granted entry 29 rfl rfl
  · exact plain_granted entry 30 rfl rfl
  · exact plain_granted entry 31 rfl rfl

theorem record_grants {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) : ∀ e ∈ dataTrace s base, Granted p s base e := by
  intro e seen
  simp only [dataTrace, List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with rfl | rfl | rfl | rfl | rfl
  · exact plain_granted entry 32 rfl rfl
  · exact load_granted entry 33 rfl rfl (fun i hi => .inl (.inr (.inr (.inl ((offset_span entry) i hi)))))
  · exact plain_granted entry 34 rfl rfl
  · exact plain_granted entry 35 rfl rfl
  · exact plain_granted entry 36 rfl rfl

private theorem restores_granted {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (n : Nat) (fit : n ≤ 13) :
    ∀ e ∈ restoreTrace s base n fit, Granted p s base e := by
  induction n with
  | zero => simp [restoreTrace]
  | succ n ih =>
    intro e seen
    rw [restoreTrace, List.mem_append, List.mem_singleton] at seen
    rcases seen with before | rfl
    · exact ih (by omega) e before
    · let i : Fin 52 := ⟨37+n, by omega⟩
      obtain ⟨_, _, op⟩ := restore_opcode n (by omega) i rfl
      exact load_granted entry i (by simp [observe, op]) (by simp [observe, op])
        (fun j hj => .inr (.inl (.inl ((spill_slot entry n (by omega)).1 j hj))))

theorem return_grants {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) : ∀ e ∈ returnTrace s base, Granted p s base e := by
  intro e seen
  simp only [returnTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with before | rfl | rfl
  · exact restores_granted entry 13 (by decide) e before
  · exact plain_granted entry 50 rfl rfl
  · exact plain_granted entry 51 rfl rfl

end Discv5.EmitFound.RISCV64
