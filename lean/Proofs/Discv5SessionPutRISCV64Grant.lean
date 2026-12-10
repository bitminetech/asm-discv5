import Proofs.Discv5SessionPutRISCV64Prologue

namespace Discv5.SessionPut.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site granulesAt)
open Discv5.Bucket.RISCV64 (Placement)

theorem caller_granules {s : Machine} {p : Placement} {base : Address}
    (entry : Entry p s base) (site : Site) (member : site ∈ sites) :
    ∀ f ∈ granulesAt (base + BitVec.ofNat 64 site.offset) site.encoding,
      (f.2 = 2 ∨ f.2 = 4) ∧ Span (callerCode base) f.1 f.2 := by
  let pc := base + BitVec.ofNat 64 site.offset
  obtain ⟨_, within2, within4⟩ := geometry member
  change site.offset + 2 ≤ 204 at within2
  have baseLimit := entry.callerValid
  change base.toNat + 208 ≤ 2^64 at baseLimit
  have align := entry.aligned
  have pcNat : pc.toNat = base.toNat + site.offset := by
    change (base + BitVec.ofNat 64 site.offset).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  intro f hit
  change f ∈ granulesAt pc site.encoding at hit
  unfold granulesAt at hit
  split at hit
  next aligned =>
    have h : pc.toNat % 4 = 0 := by
      rw [word_aligned_of_toNat] at aligned
      exact of_decide_eq_true aligned
    obtain rfl := List.mem_singleton.mp hit
    exact ⟨.inr rfl, body_span entry.callerValid (within4 (.inl (by omega)))⟩
  next _ =>
    cases encoding : site.encoding with
    | compressed half =>
      rw [encoding] at hit
      obtain rfl := List.mem_singleton.mp hit
      exact ⟨.inl rfl, body_span entry.callerValid (by omega)⟩
    | base word =>
      rw [encoding] at hit
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl
      · exact ⟨.inl rfl, body_span entry.callerValid (by omega)⟩
      · refine ⟨.inl rfl, ?_⟩
        have full := within4 (.inr (by rw [encoding]; rfl))
        change Span (callerCode base) (base + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 2) 2
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact body_span entry.callerValid (by omega)

theorem parent_granted {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (i : Index) (a : Address)
    (loads : ∀ w, (observe (sitePC base i) (siteAt i) a).read = some (a, w) → SpanOf (Readable p s) a w)
    (stores : ∀ w, (observe (sitePC base i) (siteAt i) a).write = some (a, w) → SpanOf (Writable p s) a w) :
    Granted p s base (observe (sitePC base i) (siteAt i) a) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f member
    obtain ⟨width, within⟩ := caller_granules entry (siteAt i) (site_mem i) f member
    refine ⟨width, fun j hj => ?_⟩
    have input : InputCode base (f.1 + BitVec.ofNat 64 j) := .inl (within j hj)
    exact ⟨input, entry.platform.execGrant _ input, entry.platform.ordinary _ (.inl input)⟩
  · intro b w signature j hj
    have address : b = a := by
      unfold observe Discv5.SessionFind.RISCV64.observe at signature
      dsimp only at signature
      split at signature <;> first
        | contradiction
        | exact (Prod.mk.inj (Option.some.inj signature)).1.symm
    subst b
    have allowed := loads w signature j hj
    exact ⟨allowed, entry.platform.readGrant _ allowed, entry.platform.ordinary _ (.inr (.inl allowed))⟩
  · intro b w signature j hj
    have address : b = a := by
      unfold observe Discv5.SessionFind.RISCV64.observe at signature
      dsimp only at signature
      split at signature <;> first
        | contradiction
        | exact (Prod.mk.inj (Option.some.inj signature)).1.symm
    subst b
    have allowed := stores w signature j hj
    exact ⟨allowed, entry.platform.writeGrant _ allowed, entry.platform.ordinary _ (.inr (.inr allowed))⟩

def event (base : Address) (i : Index) (addr : Address := 0) : Access :=
  observe (sitePC base i) (siteAt i) addr

theorem observed_of_address {u : Machine} {base addr : Address} {i : Index}
    (address : effectiveAddress u (siteAt i) = addr) :
    observed u (sitePC base i) (siteAt i) = event base i addr :=
  congrArg (observe (sitePC base i) (siteAt i)) address

theorem GrantedTrace.append {p : Placement} {s : Machine} {base : Address} {a b : List Access}
    (left : GrantedTrace p s base a) (right : GrantedTrace p s base b) :
    GrantedTrace p s base (a ++ b) :=
  fun _ listed => (List.mem_append.mp listed).elim (left _) (right _)

theorem GrantedTrace.one {p : Placement} {s : Machine} {base : Address} {e : Access}
    (single : Granted p s base e) : GrantedTrace p s base [e] :=
  fun _ listed => List.mem_singleton.mp listed ▸ single

theorem grant_pure {p : Placement} {s u : Machine} {base : Address}
    (entry : Entry p s base) (i : Index)
    (read : (observed u (sitePC base i) (siteAt i)).read = none)
    (write : (observed u (sitePC base i) (siteAt i)).write = none) :
    GrantedTrace p s base [observed u (sitePC base i) (siteAt i)] := by
  apply GrantedTrace.one
  exact parent_granted entry i _ (fun _ seen => (by have h := read.symm.trans seen; contradiction))
    (fun _ seen => (by have h := write.symm.trans seen; contradiction))

theorem grant_read {p : Placement} {s u : Machine} {base : Address}
    (entry : Entry p s base) (i : Index) (addr : Address) (width : Nat)
    (read : (observed u (sitePC base i) (siteAt i)).read = some (addr, width))
    (write : (observed u (sitePC base i) (siteAt i)).write = none)
    (span : SpanOf (Readable p s) addr width) : GrantedTrace p s base [observed u (sitePC base i) (siteAt i)] := by
  apply GrantedTrace.one
  apply parent_granted entry i _
  · intro w seen
    have eq := Prod.mk.inj (Option.some.inj (seen.symm.trans read))
    simpa only [eq.1, eq.2] using span
  · exact fun _ seen => (by have h := write.symm.trans seen; contradiction)

theorem grant_write {p : Placement} {s u : Machine} {base : Address}
    (entry : Entry p s base) (i : Index) (addr : Address) (width : Nat)
    (write : (observed u (sitePC base i) (siteAt i)).write = some (addr, width))
    (read : (observed u (sitePC base i) (siteAt i)).read = none)
    (span : SpanOf (Writable p s) addr width) : GrantedTrace p s base [observed u (sitePC base i) (siteAt i)] := by
  apply GrantedTrace.one
  apply parent_granted entry i _
  · exact fun _ seen => (by have h := read.symm.trans seen; contradiction)
  · intro w seen
    have eq := Prod.mk.inj (Option.some.inj (seen.symm.trans write))
    simpa only [eq.1, eq.2] using span

end Discv5.SessionPut.RISCV64
