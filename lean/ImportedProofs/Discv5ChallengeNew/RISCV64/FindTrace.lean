import Proofs.Discv5NodeFindRISCV64Run

namespace Discv5.NodeFind.RISCV64.FindTrace

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine granulesAt)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.Model.ByteEqual.RISCV64 (region_contains_offset)

set_option maxRecDepth 4096
set_option maxHeartbeats 1700000
set_option linter.unusedSimpArgs false

/-- Width-sensitive grants for NodeFind and the ByteEqual instructions it retires. -/
def Operand (p : Placement) (s : Machine) (a : Address) (w : Nat) : Prop :=
  (w = 1 ∧ DataBytes p s a) ∨
  (w = 8 ∧ a.toNat % 8 = 0 ∧ (a = context s ∨ Span (stack s) a 8))

def Precise (p : Placement) (s : Machine) (e : Access) : Prop :=
  (∀ a w, e.read = some (a, w) → Operand p s a w) ∧
  (∀ a w, e.write = some (a, w) → w = 8 ∧ Span (stack s) a 8 ∧ a.toNat % 8 = 0)

private theorem pure_event {p : Placement} {s : Machine} {base : Address} (_entry : Entry p s base)
    (site : Fin 49) (noRead : (event base site).read = none) (noWrite : (event base site).write = none) :
    Precise p s (event base site) :=
  ⟨fun _ _ h => by rw [noRead] at h; contradiction, fun _ _ h => by rw [noWrite] at h; contradiction⟩

private theorem read_event {p : Placement} {s : Machine} {base : Address} (_entry : Entry p s base)
    (site : Fin 49) (address : Address) (width : Nat) (code : (event base site address).read = some (address, width))
    (noWrite : (event base site address).write = none) (loan : Operand p s address width) :
    Precise p s (event base site address) := by
  refine ⟨?_, fun _ _ h => by rw [noWrite] at h; contradiction⟩
  intro a w access
  rw [code] at access
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj access)
  exact loan

private theorem write_event {p : Placement} {s : Machine} {base : Address} (_entry : Entry p s base)
    (site : Fin 49) (address : Address) (code : (event base site address).write = some (address, 8))
    (noRead : (event base site address).read = none) (loan : Span (stack s) address 8 ∧ address.toNat % 8 = 0) :
    Precise p s (event base site address) := by
  refine ⟨fun _ _ h => by rw [noRead] at h; contradiction, ?_⟩
  intro a w access
  rw [code] at access
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj access)
  exact ⟨rfl, loan⟩

private theorem spills_granted {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (n : Nat) (fits : n ≤ 13) {e : Access} (member : e ∈ spillsTrace s base n fits) : Precise p s e := by
  induction n with
  | zero =>
    obtain rfl := List.mem_singleton.mp member
    exact pure_event entry 0 rfl rfl
  | succ n ih =>
    let i : Fin 49 := ⟨n + 1, by omega⟩
    change e ∈ spillsTrace s base n _ ++ [event base i (spillSlot s n)] at member
    rcases List.mem_append.mp member with head | tail
    · exact ih (by omega) head
    · obtain rfl := List.mem_singleton.mp tail
      have inst := (spill_opcode n (by omega) i rfl).2.2
      apply write_event entry i _
      · simp only [event, observe, inst] <;> rfl
      · simp only [event, observe, inst] <;> rfl
      · exact spill_slot entry n (by omega)

private theorem prepare_granted {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    {e : Access} (member : e ∈ prepareTrace s base) : Precise p s e := by
  unfold prepareTrace at member
  rcases List.mem_append.mp member with head | tail
  · exact spills_granted entry 13 (by decide) head
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at tail
    rcases tail with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pure_event entry 14 rfl rfl
    · exact pure_event entry 15 rfl rfl
    · exact read_event entry 16 _ 8 rfl rfl (.inr ⟨rfl, entry.contextAligned, .inl rfl⟩)
    · exact pure_event entry 17 rfl rfl
    · exact pure_event entry 18 rfl rfl
    · exact pure_event entry 19 rfl rfl
    · exact pure_event entry 20 rfl rfl

private theorem restore_granted {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    {e : Access} (member : e ∈ exitTrace s base) : Precise p s e := by
  unfold exitTrace at member
  rcases List.mem_append.mp member with head | tail
  · unfold restoreTrace at head
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp head
    let i : Fin 49 := ⟨34 + n, by have := n.isLt; omega⟩
    have ⟨atOffset, _, inst⟩ := restore_opcode n.val n.isLt i rfl
    have pc : restorePC base n = sitePC base i := by unfold restorePC sitePC; rw [atOffset]
    change Precise p s (observe (restorePC base n) (siteAt i) (spillSlot s n))
    rw [pc]
    apply read_event entry i _ 8
    · simp only [event, observe, inst] <;> rfl
    · simp only [event, observe, inst] <;> rfl
    · exact .inr ⟨rfl, (spill_slot entry n n.isLt).2, .inr (spill_slot entry n n.isLt).1⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at tail
    rcases tail with rfl | rfl
    · exact pure_event entry 47 rfl rfl
    · exact pure_event entry 48 rfl rfl

private theorem compare_granted {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    {index : Nat} (inside : index < slotCount) {e : Access}
    (member : e ∈ compareEvents base (slotAddress (table p s) index + 0#64) (needle s)) :
    Precise p s e := by
  obtain ⟨e, head, rfl⟩ := List.mem_map.mp member
  refine ⟨?_, fun _ _ h => by contradiction⟩
  intro a w read
  change e.data.map (fun v => (v, 1)) = some (a, w) at read
  obtain ⟨v, yes, eq⟩ := Option.map_eq_some_iff.mp read
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  have listed := List.mem_filterMap.mpr ⟨e, head, yes⟩
  rw [Discv5.Model.ByteEqual.RISCV64.callTrace_reads] at listed
  obtain ⟨j, indexOK, which⟩ := List.mem_flatMap.mp listed
  have jOK := List.mem_range.mp indexOK
  refine .inl ⟨rfl, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at which
  rcases which with eq | eq
  · exact .inl (eq.symm ▸ table_span entry inside (off := 0) (width := 32) (by decide) j jOK)
  · exact .inr (eq.symm ▸ region_contains_offset _ entry.needleValid j jOK)

private theorem probe_granted {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    {index : Nat} (within : index < slotCount) {e : Access} (member : e ∈ probeTrace p s base index) :
    Precise p s e := by
  unfold probeTrace at member
  rcases List.mem_append.mp member with head | tail
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at head
    rcases head with rfl | rfl
    · exact read_event entry 21 _ 1 rfl rfl
        (.inl ⟨rfl, .inl (by simpa using table_span entry within (off := 104) (width := 1) (by decide) 0 (by decide))⟩)
    · exact pure_event entry 22 rfl rfl
  · split at tail
    · rcases List.mem_append.mp tail with before | last
      · rcases List.mem_append.mp before with first | called
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at first
          rcases first with rfl | rfl | rfl | rfl
          · exact pure_event entry 23 rfl rfl
          · exact pure_event entry 24 rfl rfl
          · exact pure_event entry 25 rfl rfl
          · exact pure_event entry 26 rfl rfl
        · exact compare_granted entry within called
      · obtain rfl := List.mem_singleton.mp last
        exact pure_event entry 27 rfl rfl
    · contradiction

private theorem scan_granted {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (index count : Nat) (bound : index + count ≤ slotCount)
    {e : Access} (member : e ∈ scanTrace p s base index count) : Precise p s e := by
  induction count generalizing index with
  | zero =>
    obtain rfl := List.mem_singleton.mp member
    exact pure_event entry 33 rfl rfl
  | succ count ih =>
    have inside : index < slotCount := by omega
    unfold scanTrace at member
    rcases List.mem_append.mp member with head | tail
    · exact probe_granted entry inside head
    · split at tail
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at tail
        rcases tail with rfl | rfl
        · exact pure_event entry 28 rfl rfl
        · exact pure_event entry 29 rfl rfl
      · rcases List.mem_append.mp tail with next | later
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at next
          rcases next with rfl | rfl | rfl
          · exact pure_event entry 30 rfl rfl
          · exact pure_event entry 31 rfl rfl
          · exact pure_event entry 32 rfl rfl
        · exact ih (index + 1) (by omega) later

theorem trace_granted {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    {e : Access} (member : e ∈ fullTrace p s base) : Precise p s e := by
  unfold fullTrace at member
  rcases List.mem_append.mp member with body | tail
  · rcases List.mem_append.mp body with begin | scan
    · exact prepare_granted entry begin
    · exact scan_granted entry 0 slotCount (by decide) scan
  · exact restore_granted entry tail

end Discv5.NodeFind.RISCV64.FindTrace
