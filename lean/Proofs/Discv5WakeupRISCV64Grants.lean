import Proofs.Discv5WakeupRISCV64Outside

namespace Discv5.Wakeup.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site granulesAt)
open Discv5.Bucket.RISCV64 (Placement Access observe)

set_option maxRecDepth 14500
set_option maxHeartbeats 3000000

def Granted (p : Placement) (s : Machine) (base : Address) (e : Access) : Prop :=
  (∀ g ∈ e.granules, ∀ i < g.2, let a := g.1 + BitVec.ofNat 64 i
    (callerCode base).Contains a ∧ p.executable a) ∧
  (∀ a n, e.read = some (a, n) → ∀ i < n, let addr := a + BitVec.ofNat 64 i
    CanRead p s addr ∧ p.readable addr) ∧
  ∀ a n, e.write = some (a, n) → ∀ i < n, let addr := a + BitVec.ofNat 64 i
    CanWrite p s addr ∧ p.writable addr ∧ p.ordinary (p.physical addr)

theorem fetch_granted {p : Placement} {s : Machine} {base : Address} {site : Site}
    (entry : FrameEntry p s base) (member : site ∈ sites) (g : Address × Nat)
    (seen : g ∈ granulesAt (base + BitVec.ofNat 64 site.offset) site.encoding) (i : Nat) (fit : i < g.2) :
    let a := g.1 + BitVec.ofNat 64 i
    (callerCode base).Contains a ∧ p.executable a := by
  dsimp only
  let pc := base + BitVec.ofNat 64 site.offset
  have bound := (geometry member).2
  have valid := entry.callerValid
  change base.toNat + 142 ≤ 2^64 at valid
  change site.offset + 4 ≤ 142 at bound
  change g ∈ granulesAt pc site.encoding at seen
  have owned : (callerCode base).Contains (g.1 + BitVec.ofNat 64 i) := by
    unfold granulesAt at seen
    split at seen
    · rw [List.mem_singleton] at seen
      subst g
      exact Discv5.Action.RISCV64.region_span entry.callerValid bound i fit
    · cases same : site.encoding <;> rw [same] at seen
      · rw [List.mem_singleton] at seen
        subst g
        exact Discv5.Action.RISCV64.region_span entry.callerValid (show site.offset + 2 ≤ 142 by omega) i fit
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
        rcases seen with rfl | rfl
        · exact Discv5.Action.RISCV64.region_span entry.callerValid (show site.offset + 2 ≤ 142 by omega) i fit
        · rw [BitVec.add_assoc, show 2#64 = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_add]
          exact Discv5.Action.RISCV64.region_span entry.callerValid bound (2 + i) (by change i < 2 at fit; omega)
  exact ⟨owned, entry.platform.execGrant _ owned⟩

theorem event_granted {p : Placement} {s : Machine} {base : Address}
    (entry : FrameEntry p s base) (i : Index) (addr : Address)
    (reads : ∀ a n, (observe 0 (siteAt i) addr).read = some (a, n) → ∀ j < n, CanRead p s (a + BitVec.ofNat 64 j))
    (writes : ∀ a n, (observe 0 (siteAt i) addr).write = some (a, n) → ∀ j < n, CanWrite p s (a + BitVec.ofNat 64 j)) :
    Granted p s base (event base i addr) := by
  refine ⟨fetch_granted entry (site_mem i), ?_, ?_⟩
  · intro a n hit j fits
    have permit := reads a n hit j fits
    exact ⟨permit, entry.platform.readGrant _ permit⟩
  · intro a n hit j fits
    have permit := writes a n hit j fits
    exact ⟨permit, entry.platform.writeGrant _ permit, entry.platform.normal _ permit⟩

theorem plain_granted {p : Placement} {s : Machine} {base : Address}
    (entry : FrameEntry p s base) (i : Index) (read : (observe 0 (siteAt i) 0).read = none)
    (write : (observe 0 (siteAt i) 0).write = none) : Granted p s base (event base i) := by
  apply event_granted entry i
  · intro _ _ h; rw [read] at h; cases h
  · intro _ _ h; rw [write] at h; cases h

theorem read_granted {p : Placement} {s : Machine} {base a : Address}
    (entry : FrameEntry p s base) (i : Index) (n : Nat)
    (read : (observe 0 (siteAt i) a).read = some (a, n))
    (write : (observe 0 (siteAt i) a).write = none)
    (loan : ∀ j < n, CanRead p s (a + BitVec.ofNat 64 j)) : Granted p s base (event base i a) := by
  apply event_granted entry i
  · intro _ _ h; rw [read] at h; cases h; exact loan
  · intro _ _ h; rw [write] at h; cases h

theorem write_granted {p : Placement} {s : Machine} {base a : Address}
    (entry : FrameEntry p s base) (i : Index)
    (read : (observe 0 (siteAt i) a).read = none)
    (write : (observe 0 (siteAt i) a).write = some (a, 8))
    (loan : ∀ j < 8, CanWrite p s (a + BitVec.ofNat 64 j)) : Granted p s base (event base i a) := by
  apply event_granted entry i
  · intro _ _ h; rw [read] at h; cases h
  · intro _ _ h; rw [write] at h; cases h; exact loan

theorem selection_grants {p : Placement} {s : Machine} {base : Address}
    (entry : FrameEntry p s base) (group : Selection) : ∀ e ∈ group.events base, Granted p s base e := by
  cases group <;> intro e seen <;>
    simp only [Selection.events, Selection.compare, Selection.negate, Selection.diff, Selection.mask, Selection.select,
      List.mem_cons, List.not_mem_nil, or_false] at seen <;>
    rcases seen with rfl | rfl | rfl | rfl | rfl
  all_goals exact plain_granted entry _ rfl rfl

theorem scan_grants {p : Placement} {s current : Machine} {base pointer : Address} {n : Nat}
    (entry : FrameEntry p s base) (readable : scanReadable p s pointer n) :
    ∀ e ∈ scanTrace p current base pointer n, Granted p s base e := by
  induction n generalizing pointer with
  | zero => simp [scanTrace]
  | succ n ih =>
    intro e seen
    simp only [scanTrace, slotTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at seen
    rcases seen with (((rfl | rfl) | branch) | (rfl | rfl | rfl)) | tail
    · apply read_granted entry 19 1 rfl rfl
      intro j hj
      have eq : j = 0 := by omega
      subst j
      simpa using (show CanRead p s (pointer + 124#64) from .inr (.inr readable.1))
    · exact plain_granted entry 20 rfl rfl
    · by_cases empty : markerAt p current pointer = 0
      · simp [empty] at branch
      · rw [if_neg empty] at branch
        simp only [List.mem_append, List.mem_singleton] at branch
        rcases branch with rfl | selection
        · exact read_granted entry 21 8 rfl rfl (fun j hj => .inr (.inr (readable.2.1 j hj)))
        · exact selection_grants entry .request e selection
    · exact plain_granted entry 27 rfl rfl
    · exact plain_granted entry 28 rfl rfl
    · exact plain_granted entry 29 rfl rfl
    · exact ih readable.2.2.2 e tail

theorem prologue_grants {p : Placement} {s : Machine} {base : Address}
    (entry : FrameEntry p s base) : ∀ e ∈ prologueTrace base s ++ [event base 5], Granted p s base e := by
  intro e seen
  simp only [prologueTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with (rfl | rfl | rfl | rfl | rfl) | rfl
  · exact plain_granted entry 0 rfl rfl
  · exact write_granted entry 1 rfl rfl (fun j hj => .inl ((saved_span entry .link).1 j hj))
  · exact write_granted entry 2 rfl rfl (fun j hj => .inl ((saved_span entry .minimum).1 j hj))
  · exact write_granted entry 3 rfl rfl (fun j hj => .inl ((saved_span entry .state).1 j hj))
  · exact write_granted entry 4 rfl rfl (fun j hj => .inl ((saved_span entry .scratch).1 j hj))
  · exact plain_granted entry 5 rfl rfl

theorem refresh_grants {p : Placement} {s : Machine} {base refresh : Address}
    (entry : FrameEntry p s base) : ∀ e ∈ refreshTrace base refresh, Granted p s base e := by
  intro e seen
  simp only [refreshTrace, List.mem_append, List.mem_singleton] at seen
  rcases seen with rfl | tail
  · exact plain_granted entry 9 rfl rfl
  · by_cases zero : refresh = 0#64
    · simp [zero] at tail
    · rw [if_neg zero] at tail
      exact selection_grants entry .refresh e tail

theorem compute_grants {p : Placement} {s current : Machine} {base : Address}
    (entry : FrameEntry p s base) :
    ∀ e ∈ computeTrace p current base (scratch s) (statePointer p s), Granted p s base e := by
  intro e seen
  simp only [computeTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with (((rfl | rfl | rfl) | refresh) | (rfl | rfl | rfl | rfl)) | scan
  · exact read_granted entry 6 8 rfl rfl (fun j hj => .inr (.inl (descriptor_span entry j hj)))
  · exact read_granted entry 7 8 rfl rfl (fun j hj => .inr (.inr (timer_word_span entry 160 (by decide) j hj)))
  · exact read_granted entry 8 8 rfl rfl (fun j hj => .inr (.inr (timer_word_span entry 168 (by decide) j hj)))
  · exact refresh_grants entry e refresh
  · exact plain_granted entry 15 rfl rfl
  · exact plain_granted entry 16 rfl rfl
  · exact plain_granted entry 17 rfl rfl
  · exact plain_granted entry 18 rfl rfl
  · exact scan_grants entry (all_requests_readable entry) e scan

theorem invoke_grants {p : Placement} {s : Machine} {base : Address} (entry : FrameEntry p s base) :
    ∀ e ∈ [event base 30, event base 31, event base 32, event base 33], Granted p s base e := by
  intro e seen
  simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with rfl | rfl | rfl | rfl
  all_goals exact plain_granted entry _ rfl rfl

theorem finish_grants {p : Placement} {s : Machine} {base result : Address} (entry : FrameEntry p s base)
    (owned : result ≠ 0#64 → ∀ j < 8, CanWrite p s (result + 16#64 + BitVec.ofNat 64 j)) :
    ∀ e ∈ payloadTrace base result ++ restoreTrace base s, Granted p s base e := by
  intro e seen
  simp only [payloadTrace, restoreTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with ((rfl | payload) | (rfl | rfl | rfl | rfl | rfl | rfl))
  · exact plain_granted entry 34 rfl rfl
  · by_cases zero : result = 0#64
    · simp [zero] at payload
    · rw [if_neg zero] at payload
      simp only [List.mem_singleton] at payload
      subst e
      exact write_granted entry 35 rfl rfl (owned zero)
  · exact read_granted entry 36 8 rfl rfl (fun j hj => .inl ((saved_span entry .link).1 j hj))
  · exact read_granted entry 37 8 rfl rfl (fun j hj => .inl ((saved_span entry .minimum).1 j hj))
  · exact read_granted entry 38 8 rfl rfl (fun j hj => .inl ((saved_span entry .state).1 j hj))
  · exact read_granted entry 39 8 rfl rfl (fun j hj => .inl ((saved_span entry .scratch).1 j hj))
  · exact plain_granted entry 40 rfl rfl
  · exact plain_granted entry 41 rfl rfl

end Discv5.Wakeup.RISCV64
