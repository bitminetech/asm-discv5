import Proofs.Discv5ReqidOutRISCV64Deterministic
import Requirements.Discv5ReqidOutRISCV64

namespace Discv5.ReqidOut.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine granulesAt)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.Model.ByteEqual.RISCV64 (region_contains_offset)

set_option maxRecDepth 4096
set_option maxHeartbeats 1700000
set_option linter.unusedSimpArgs false

private theorem caller_fetch {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (site : Fin 36) (data : Address) : ∀ f ∈ (event base site data).granules,
      (f.2 = 2 ∨ f.2 = 4) ∧ ∀ i < f.2,
        InputCode base (f.1 + BitVec.ofNat 64 i) ∧ p.executable (f.1 + BitVec.ofNat 64 i) := by
  let off := (siteAt site).offset
  let pc := sitePC base site
  obtain ⟨_, within2, within4⟩ := geometry (site_mem site)
  change off + 2 ≤ 82 at within2
  have baseLimit := entry.callerValid
  change base.toNat + 84 ≤ 2^64 at baseLimit
  have align := entry.alignment
  have pcNat : pc.toNat = base.toNat + off := by
    have small : off < 2^64 := by omega
    have sum : base.toNat + off < 2^64 := by omega
    change (base + BitVec.ofNat 64 off).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt sum]
  intro f hit
  change f ∈ granulesAt pc (siteAt site).encoding at hit
  have hasSpan : (f.2 = 2 ∨ f.2 = 4) ∧ Span (callerCode base) f.1 f.2 := by
    unfold granulesAt at hit
    split at hit
    next aligned =>
      have h : pc.toNat % 4 = 0 := by
        rw [word_aligned_of_toNat] at aligned
        exact of_decide_eq_true aligned
      have o : off % 4 = 0 := by omega
      obtain rfl := List.mem_singleton.mp hit
      exact ⟨.inr rfl, body_span entry.callerValid (within4 (.inl o))⟩
    next _ =>
      cases encoding : (siteAt site).encoding with
      | compressed half =>
        rw [encoding] at hit
        obtain rfl := List.mem_singleton.mp hit
        exact ⟨.inl rfl, body_span entry.callerValid (off := off) (width := 2) (by omega)⟩
      | base word =>
        rw [encoding] at hit
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
        rcases hit with rfl | rfl
        · exact ⟨.inl rfl, body_span entry.callerValid (off := off) (width := 2) (by omega)⟩
        · refine ⟨.inl rfl, ?_⟩
          have full := within4 (.inr (by rw [encoding]; rfl))
          have addr : pc + 2#64 = base + BitVec.ofNat 64 (off + 2) := by
            change base + BitVec.ofNat 64 off + BitVec.ofNat 64 2 = _
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          rw [addr]
          exact body_span entry.callerValid (by omega)
  exact ⟨hasSpan.1, fun i hi => ⟨.inl (hasSpan.2 i hi), entry.platform.execGrant _ (.inl (hasSpan.2 i hi))⟩⟩

private theorem pure_event {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (site : Fin 36) (noRead : (event base site).read = none) (noWrite : (event base site).write = none) :
    Granted p s base (event base site) :=
  ⟨caller_fetch entry site 0, fun _ _ h => by rw [noRead] at h; contradiction,
    fun _ _ h => by rw [noWrite] at h; contradiction⟩

private theorem read_event {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (site : Fin 36) (address : Address) (width : Nat) (code : (event base site address).read = some (address, width))
    (noWrite : (event base site address).write = none)
    (loan : ∀ i < width, InputData p s (address + BitVec.ofNat 64 i) ∨
      (stack s).Contains (address + BitVec.ofNat 64 i)) :
    Granted p s base (event base site address) := by
  refine ⟨caller_fetch entry site address, ?_, fun _ _ h => by rw [noWrite] at h; contradiction⟩
  intro a w access i hi
  rw [code] at access
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj access)
  exact ⟨loan i hi, entry.platform.readGrant _ (loan i hi)⟩

private theorem write_event {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (site : Fin 36) (address : Address) (width : Nat) (code : (event base site address).write = some (address, width))
    (noRead : (event base site address).read = none) (loan : Span (stack s) address width) :
    Granted p s base (event base site address) := by
  refine ⟨caller_fetch entry site address, fun _ _ h => by rw [noRead] at h; contradiction, ?_⟩
  intro a w access i hi
  rw [code] at access
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj access)
  exact ⟨.inr (loan i hi), entry.platform.writeGrant _ (loan i hi), entry.platform.normal _ (loan i hi)⟩

private theorem spills_granted {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (n : Nat) (fits : n ≤ 13) {e : Access} (member : e ∈ spillsTrace s base n fits) : Granted p s base e := by
  induction n with
  | zero =>
    obtain rfl := List.mem_singleton.mp member
    exact pure_event entry 0 rfl rfl
  | succ n ih =>
    let i : Fin 36 := ⟨n + 1, by omega⟩
    change e ∈ spillsTrace s base n _ ++ [event base i (spillSlot s n)] at member
    rcases List.mem_append.mp member with head | tail
    · exact ih (by omega) head
    · obtain rfl := List.mem_singleton.mp tail
      have inst := (spill_opcode n (by omega) i rfl).2.2
      apply write_event entry i _ 8
      · simp only [event, observe, inst] <;> rfl
      · simp only [event, observe, inst] <;> rfl
      · exact (spill_slot entry n (by omega)).1

theorem prepare_granted {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    {e : Access} (member : e ∈ prepareTrace s base) : Granted p s base e := by
  unfold prepareTrace at member
  rcases List.mem_append.mp member with head | tail
  · exact spills_granted entry 13 (by decide) head
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at tail
    rcases tail with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pure_event entry 14 rfl rfl
    · exact pure_event entry 15 rfl rfl
    · exact pure_event entry 16 rfl rfl
    · exact pure_event entry 17 rfl rfl
    · exact pure_event entry 18 rfl rfl
    · exact read_event entry 19 _ 8 rfl rfl (fun i hi => .inl (.inl (length_span entry i hi)))

theorem restore_granted {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    {e : Access} (member : e ∈ exitTrace s base) : Granted p s base e := by
  unfold exitTrace at member
  rcases List.mem_append.mp member with head | tail
  · unfold restoreTrace at head
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp head
    let i : Fin 36 := ⟨21 + n, by have := n.isLt; omega⟩
    have ⟨atOffset, _, inst⟩ := restore_opcode n.val n.isLt i rfl
    have pc : restorePC base n = sitePC base i := by unfold restorePC sitePC; rw [atOffset]
    change Granted p s base (observe (restorePC base n) (siteAt i) (spillSlot s n))
    rw [pc]
    apply read_event entry i _ 8
    · simp only [event, observe, inst] <;> rfl
    · simp only [event, observe, inst] <;> rfl
    · exact fun i hi => .inr ((spill_slot entry n n.isLt).1 i hi)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at tail
    rcases tail with rfl | rfl
    · exact pure_event entry 34 rfl rfl
    · exact pure_event entry 35 rfl rfl

theorem call_granted {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    Granted p s base (event base 20) := pure_event entry 20 rfl rfl

private theorem child_width {p : Placement} {s t : Machine} {base : Address}
    {trace : List RLPBytes.RISCV64.Access} (replay : RLPBytes.RISCV64.Retires (layout p) base s trace t) :
    ∀ ev ∈ trace, ∀ f ∈ ev.granules, f.2 = 2 ∨ f.2 = 4 := by
  induction replay with
  | done =>
    intro ev h
    exact (List.not_mem_nil h).elim
  | next site _ _ _ _ _ _ _ _ ih =>
    intro ev listed f whereIn
    rcases List.mem_cons.mp listed with head | tail
    · subst ev
      change f ∈ Discv5.LoadBE.RISCV64.granulesAt _ site.encoding.loadEncoding at whereIn
      unfold Discv5.LoadBE.RISCV64.granulesAt at whereIn
      split at whereIn
      · obtain rfl := List.mem_singleton.mp whereIn
        exact Or.inr rfl
      · cases enc : site.encoding <;> simp only [enc, RLPBytes.RISCV64.Encoding.loadEncoding] at whereIn
        · obtain rfl := List.mem_singleton.mp whereIn
          exact Or.inl rfl
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at whereIn
          rcases whereIn with rfl | rfl <;> exact Or.inl rfl
    · exact ih ev tail f whereIn

theorem adapt_granted {p : Placement} {initial s t : Machine} {base : Address}
    {trace : List RLPBytes.RISCV64.Access} (entry : Entry p initial base)
    (args : ChildArgs p initial base s)
    (run : RLPBytes.RISCV64.Completed (layout p) (target base) (childState base s) t trace)
    (e : RLPBytes.RISCV64.Access) (member : e ∈ trace)
    (grant : RLPBytes.RISCV64.Granted (layout p) (target base) (childState base s) e) :
    Granted p initial base (childAccess e) := by
  obtain ⟨_, fetch, reads, writes⟩ := grant
  refine ⟨?_, ?_, ?_⟩
  · intro f listed
    obtain ⟨span, grant⟩ := fetch f listed
    exact ⟨child_width run.1 e member f listed, fun i hi => ⟨.inr (span i hi), grant i hi⟩⟩
  · intro a width any i hi
    cases observed : e.read with
    | none => simp [childAccess, observed] at any
    | some addr =>
      have exactAddr : (addr, 1) = (a, width) := Option.some.inj
        (by simpa only [childAccess, observed, Option.map_some] using any)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj exactAddr
      obtain ⟨inside, permit⟩ := reads addr observed
      rw [child_in args] at inside
      have zero : i = 0 := by omega
      simpa only [zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
        And.intro (Or.inl (Or.inr inside) : InputData p initial addr ∨ (stack initial).Contains addr) permit
  · intro a width any i hi
    cases observed : e.write with
    | none => simp [childAccess, observed] at any
    | some pair =>
      obtain ⟨addr, byte⟩ := pair
      have exactAddr : (addr, 1) = (a, width) := Option.some.inj
        (by simpa only [childAccess, observed, Option.map_some] using any)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj exactAddr
      obtain ⟨inside, permit⟩ := writes addr byte observed
      rw [child_out args] at inside
      have zero : i = 0 := by omega
      simpa only [zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
        And.intro (Or.inl inside : (output p initial).Contains addr ∨ (stack initial).Contains addr)
          (And.intro permit (entry.platform.outputOrdinary _ inside))

end Discv5.ReqidOut.RISCV64
