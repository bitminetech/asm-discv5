import Proofs.Discv5ActionRISCV64Run

namespace Discv5.Action.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site Encoding granulesAt)
open Discv5.Bucket.RISCV64 (Placement Access observe slotAddress pushState push_sp)

set_option maxRecDepth 14000
set_option maxHeartbeats 1900000

theorem fetch_granted {p : Placement} {s : Machine} {base : Address} {extent : Nat} (entry : Entry p extent s base)
    {site : Site} (member : site ∈ sites) (fetch : Address × Nat)
    (fromSite : fetch ∈ granulesAt (base + BitVec.ofNat 64 site.offset) site.encoding) (i : Nat) (fit : i < fetch.2) :
    let addr := fetch.1 + BitVec.ofNat 64 i
    (callerCode base).Contains addr ∧ p.executable addr := by
  dsimp only
  have bounds := (geometry member).2.2
  let pc := base + BitVec.ofNat 64 site.offset
  have ordinary : ∀ j < 4, (callerCode base).Contains (pc + BitVec.ofNat 64 j) := body_span entry.callerValid bounds
  have owns : (callerCode base).Contains (fetch.1 + BitVec.ofNat 64 i) := by
    change fetch ∈ granulesAt pc site.encoding at fromSite
    unfold granulesAt at fromSite
    split at fromSite
    · simp only [List.mem_singleton] at fromSite
      subst fetch
      exact ordinary i fit
    · cases h : site.encoding <;> rw [h] at fromSite
      · simp only [List.mem_singleton] at fromSite
        subst fetch
        exact ordinary i (by change i < 2 at fit; omega)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at fromSite
        rcases fromSite with rfl | rfl
        · exact ordinary i (by change i < 2 at fit; omega)
        · rw [BitVec.add_assoc, show 2#64 = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_add]
          exact ordinary (2 + i) (by change i < 2 at fit; omega)
  exact ⟨owns, entry.platform.execGrant _ (.inl owns)⟩

theorem observation_granted {p : Placement} {s : Machine} {base : Address} {extent : Nat} (entry : Entry p extent s base)
    {site : Site} (member : site ∈ sites) (address : Address)
    (read : ∀ a n, (observe 0 site address).read = some (a, n) → ∀ i < n, CanRead p s (a + BitVec.ofNat 64 i))
    (write : ∀ a n, (observe 0 site address).write = some (a, n) → ∀ i < n, CanWrite p s (a + BitVec.ofNat 64 i)) :
    BodyGranted p base s (observe (base + BitVec.ofNat 64 site.offset) site address) := by
  refine ⟨site_within entry member, fetch_granted entry member, ?_, ?_⟩
  · intro a n h
    intro i hi
    have owned := read a n h i hi
    exact ⟨owned, entry.platform.readGrant _ owned⟩
  · intro a n h
    intro i hi
    have owned := write a n h i hi
    exact ⟨owned, entry.platform.writeGrant _ owned⟩

theorem static_granted {p : Placement} {s : Machine} {base : Address} {extent : Nat} (entry : Entry p extent s base)
    (index : Fin 49) (read : (observe 0 (siteAt index) 0).read = none)
    (write : (observe 0 (siteAt index) 0).write = none) :
    BodyGranted p base s (plain base index) := by
  apply observation_granted entry (site_mem index)
  · intro a n h
    rw [read] at h
    contradiction
  · intro a n h
    rw [write] at h
    contradiction


theorem load_granted {p : Placement} {extent : Nat} {s : Machine} {base : Address} (entry : Entry p extent s base)
    (i : SiteIndex) (a : Address) (read : (observe 0 (siteAt i) a).read = some (a, 8))
    (write : (observe 0 (siteAt i) a).write = none)
    (loan : ∀ j < 8, CanRead p s (a + BitVec.ofNat 64 j)) : BodyGranted p base s (accessed base i a) := by
  apply observation_granted entry (site_mem i)
  · intro b n hit
    rw [read] at hit
    cases hit
    exact loan
  · intro b n hit
    rw [write] at hit
    cases hit

theorem store_granted {p : Placement} {extent : Nat} {s : Machine} {base : Address} (entry : Entry p extent s base)
    (i : SiteIndex) (a : Address) (read : (observe 0 (siteAt i) a).read = none)
    (write : (observe 0 (siteAt i) a).write = some (a, 8))
    (loan : ∀ j < 8, CanWrite p s (a + BitVec.ofNat 64 j)) : BodyGranted p base s (accessed base i a) := by
  apply observation_granted entry (site_mem i)
  · intro b n hit
    rw [read] at hit
    cases hit
  · intro b n hit
    rw [write] at hit
    cases hit
    exact loan

theorem stack_spill_granted {p : Placement} {extent : Nat} {s : Machine} {base : Address}
    (entry : Entry p extent s base) (n : Nat) (bound : n ≤ 13) :
    ∀ e ∈ pushTrace p s base n, BodyGranted p base s e := by
  induction n with
  | zero =>
    intro e hit
    change e ∈ [observed s base (siteAt 0)] at hit
    rw [List.mem_singleton] at hit
    subst e
    have same : observed s base (siteAt 0) = plain base 0 := by
      change observe base (siteAt 0) 0 = observe (base + 0#64) (siteAt 0) 0
      rw [BitVec.add_zero]
    rw [same]
    exact static_granted entry 0 rfl rfl
  | succ n ih =>
    intro e hit
    have index : n + 1 < 49 := by omega
    rw [pushTrace, dif_pos index, List.mem_append, List.mem_singleton] at hit
    rcases hit with before | rfl
    · exact ih (by omega) e before
    · let j : SiteIndex := ⟨n+1, index⟩
      obtain ⟨offset, _, op⟩ := spill_opcode n (by omega) j rfl
      have loc : sitePC base j = Discv5.Bucket.RISCV64.slotPC base n := by rw [sitePC, offset]; rfl
      have address : effectiveAddress (pushState p s base n) (siteAt j) = slotAddress s n := by
        unfold effectiveAddress
        rw [op]
        change ((pushState p s base n).regs.get? .x2).getD 0 +
          (BitVec.ofNat 12 (8*n)).signExtend 64 = _
        rw [push_sp]
        have imm : (BitVec.ofNat 12 (8*n)).signExtend 64 = BitVec.ofNat 64 (8*n) := by
          match n with
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => rfl
          | _ + 13 => omega
        rw [imm]
        rfl
      change BodyGranted p base s (observed (pushState p s base n) (Discv5.Bucket.RISCV64.slotPC base n) (siteAt j))
      rw [← loc, observed, address]
      exact store_granted entry j (slotAddress s n) (by simp [observe, op]) (by simp [observe, op])
        (fun i hi => .inl ((spill_slot entry n (by omega)).1 i hi))

theorem prelude_granted {p : Placement} {extent : Nat} {s : Machine} {base : Address}
    (entry : Entry p extent s base) : ∀ e ∈ firstTrace p s base, BodyGranted p base s e := by
  intro e seen
  simp only [firstTrace, List.mem_append, headerTrace, List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with ((spill | (rfl | rfl | rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl | rfl))
  · exact stack_spill_granted entry 13 (by decide) e spill
  · exact static_granted entry 14 rfl rfl
  · exact static_granted entry 15 rfl rfl
  · exact static_granted entry 16 rfl rfl
  · exact load_granted entry 17 _ rfl rfl (fun j hi => .inl (context_span entry j hi))
  · exact load_granted entry 18 _ rfl rfl (fun j hi => .inr (.inr (count_span entry j hi)))
  · exact load_granted entry 19 _ rfl rfl (fun j hi => .inr (.inr (header_span entry j hi)))
  · exact static_granted entry 20 rfl rfl
  · exact static_granted entry 21 rfl rfl
  · exact static_granted entry 22 rfl rfl
  · exact static_granted entry 23 rfl rfl

theorem reserve_granted {p : Placement} {extent : Nat} {s : Machine} {base : Address}
    (entry : Entry p extent s base) : ∀ e ∈ reserveTrace p s base, BodyGranted p base s e := by
  intro e seen
  simp only [reserveTrace, List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact static_granted entry 24 rfl rfl
  · exact static_granted entry 25 rfl rfl
  · exact static_granted entry 26 rfl rfl
  · exact store_granted entry 27 _ rfl rfl (fun j hi => .inr (count_span entry j hi))
  · exact static_granted entry 28 rfl rfl
  · exact static_granted entry 29 rfl rfl
  · exact static_granted entry 30 rfl rfl

theorem emit_granted {p : Placement} {extent : Nat} {s : Machine} {base : Address}
    (entry : Entry p extent s base) (fits : size s ≤ available p s) :
    ∀ e ∈ emitTrace p s base, BodyGranted p base s e := by
  intro e seen
  simp only [emitTrace, List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with rfl | rfl | rfl
  · apply store_granted entry 31 _ rfl rfl
    intro j hi
    have requested := entry.requestHeader
    change 16 ≤ size s at requested
    exact .inr (output_span entry fits j (by omega))
  · exact store_granted entry 32 _ rfl rfl (fun j hi => .inr (output_slice entry fits 8 (by decide) j hi))
  · exact static_granted entry 33 rfl rfl

theorem return_granted {p : Placement} {extent : Nat} {s : Machine} {base : Address}
    (entry : Entry p extent s base) : ∀ e ∈ returnTrace s base, BodyGranted p base s e := by
  intro e seen
  simp only [returnTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with loaded | (rfl | rfl)
  · unfold restoreTrace at loaded
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp loaded
    let j : SiteIndex := ⟨34 + i.val, by have := i.isLt; omega⟩
    obtain ⟨offset, _, op⟩ := restore_opcode i i.isLt j rfl
    change BodyGranted p base s (observe (base + BitVec.ofNat 64 (88 + 2 * i.val)) (siteAt j) (slotAddress s i))
    rw [← offset]
    exact load_granted entry j (slotAddress s i) (by simp [observe, op]) (by simp [observe, op])
      (fun k hk => .inr (.inl ((spill_slot entry i i.isLt).1 k hk)))
  · exact static_granted entry 47 rfl rfl
  · exact static_granted entry 48 rfl rfl

theorem child_granted {p : Placement} {extent : Nat} {s v : Machine} {base : Address}
    (callee : Equal Discv5.Zero.RISCV64.requirements) (entry : Entry p extent s base)
    (before : Frame p s (entered p s base)) (fits : size s ≤ available p s)
    (run : Discv5.Zero.RISCV64.Completed (target base) (entered p s base) v (childTrace p s base)) :
    ∀ e ∈ childTrace p s base, ChildGranted p base s e := by
  intro e h
  have permissions := (callee.memorySafety _ _ _ _ _ _ (zero_entry entry before fits) run).1 e h
  obtain ⟨pc, fetch, writes⟩ := permissions
  refine ⟨pc, fetch, ?_⟩
  intro a touch
  have inside := (writes a touch).1
  rw [child_output] at inside
  exact ⟨output_owned entry fits a inside, (writes a touch).2⟩

theorem footprint {p : Placement} {base : Address} {s : Machine} {path : Transcript}
    (body : ∀ e ∈ path.body, BodyGranted p base s e) (child : ∀ e ∈ path.child, ChildGranted p base s e)
    (a : Address) (belongs : PhysicalFootprint p path a) : ∃ v, Protected p base s v ∧ p.physical v = a := by
  rcases belongs with ⟨e, seen, ⟨g, fetch, i, within, rfl⟩ | ⟨b, w, read | write, i, within, rfl⟩⟩ |
    ⟨e, seen, ⟨g, fetch, i, within, rfl⟩ | ⟨b, wrote, rfl⟩⟩
  · exact ⟨_, .inl (.inl ((body e seen).2.1 g fetch i within).1), rfl⟩
  · exact ⟨_, .inr ((body e seen).2.2.1 b w read i within).1, rfl⟩
  · exact ⟨_, .inr (.inr ((body e seen).2.2.2 b w write i within).1), rfl⟩
  · exact ⟨_, .inl (.inr ((child e seen).2.1 g fetch i within).1), rfl⟩
  · exact ⟨_, .inr (.inr (.inr ((child e seen).2.2 b wrote).1)), rfl⟩

end Discv5.Action.RISCV64
