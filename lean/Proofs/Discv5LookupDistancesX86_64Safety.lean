import Proofs.Discv5LookupDistancesX86_64Run

namespace Discv5.LookupDistances.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in spillAddress prologueTrace prologueEvent)

set_option maxRecDepth 5000 in
private theorem caller_grant {a : Authority} {s : Cpu} (entry : Entry a s) (i : Fin 44) :
    FetchGrant a s (s.rip + BitVec.ofNat 64 offsets[i.val]!) := by
  have lengths : ∀ j : Fin 44, offsets[j.val]! + instructions[j.val]!.len ≤ 127 := by decide +kernel
  have fits := lengths i
  have index : i.val < callerSites.length := i.isLt
  have mem : (offsets[i.val]!, instructions[i.val]!) ∈ callerSites := by
    have known := List.getElem_mem index
    change (offsets.zip instructions)[i.val]'index ∈ _ at known
    rw [List.getElem_zip] at known
    simpa only [getElem!_pos offsets i.val i.isLt, getElem!_pos instructions i.val i.isLt] using known
  refine .inl ⟨(offsets[i.val]!, instructions[i.val]!), mem, rfl, ?_⟩
  intro byte within
  change byte < instructions[i.val]!.len at within
  have own : (callerCode s).Contains (s.rip + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 byte) := by
    change (callerCode s).Contains ((callerCode s).base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 byte)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact offset_in entry.callerCodeValid (by change offsets[i.val]! + byte < 127; omega)
  exact ⟨own, entry.callerExecutable _ own⟩

private theorem plain {a : Authority} {s : Cpu} (entry : Entry a s) (i : Fin 44) :
    Granted a s ⟨s.rip + BitVec.ofNat 64 offsets[i.val]!, none, none⟩ :=
  ⟨caller_grant entry i, by simp, by simp⟩

private theorem spill_grant {a : Authority} {s : Cpu} (entry : Entry a s) (i : Fin 44)
    {n : Nat} (positive : 0 < n) (fit : n ≤ 8) :
    Granted a s ⟨s.rip + BitVec.ofNat 64 offsets[i.val]!, none, some (spillAddress s n, 8)⟩ := by
  refine ⟨caller_grant entry i, by simp, ?_⟩
  intro addr width equal
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj equal)
  refine ⟨rfl, ?_⟩
  intro j hj
  have inside := slot_contains entry positive fit hj
  exact ⟨inside, entry.stackWritable _ inside⟩

private theorem reload_grant {a : Authority} {s : Cpu} (entry : Entry a s) (i : Fin 44)
    {n : Nat} (positive : 0 < n) (fit : n ≤ 8) :
    Granted a s ⟨s.rip + BitVec.ofNat 64 offsets[i.val]!, some (spillAddress s n, 8), none⟩ := by
  refine ⟨caller_grant entry i, ?_, by simp⟩
  intro addr width equal
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj equal)
  refine ⟨rfl, stack s, .inr (.inr (.inl rfl)), ?_⟩
  intro j hj
  have inside := slot_contains entry positive fit hj
  exact ⟨inside, entry.stackReadable _ inside⟩

private theorem return_grant {a : Authority} {s : Cpu} (entry : Entry a s) :
    Granted a s ⟨s.rip + 126#64, some (s.regs.rsp, 8), none⟩ := by
  refine ⟨caller_grant entry 43, ?_, by simp⟩
  intro addr width equal
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj equal)
  refine ⟨rfl, returnSlot s, .inr (.inr (.inr rfl)), ?_⟩
  intro j hj
  have inside := offset_in entry.returnSlotValid hj
  exact ⟨inside, entry.returnReadable _ inside⟩

private theorem push_granted {a : Authority} {s : Cpu} (entry : Entry a s)
    (n : Nat) (fit : n ≤ 6) {event : Access} (mem : event ∈ prologueTrace s n) : Granted a s event := by
  induction n with
  | zero => contradiction
  | succ n prev =>
    rw [prologueTrace, List.mem_append, List.mem_singleton] at mem
    rcases mem with old | rfl
    · exact prev (by omega) old
    · unfold prologueEvent
      rw [(push_instruction n (by omega)).2.2]
      exact spill_grant entry ⟨n, by omega⟩ (by omega) (by omega)

private theorem initial_granted {a : Authority} {s : Cpu} (entry : Entry a s)
    {event : Access} (mem : event ∈ initialTrace s) : Granted a s event := by
  simp only [initialTrace, List.mem_append, invokeTrace, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with steps | rfl | rfl
  · exact push_granted entry 6 (by decide) steps
  · exact plain entry 6
  · exact spill_grant entry 7 (n := 8) (by decide) (by decide)

private theorem pop_granted {a : Authority} {s : Cpu} (entry : Entry a s)
    (n : Nat) (fit : n ≤ 6) {event : Access} (mem : event ∈ popTrace s n) : Granted a s event := by
  induction n with
  | zero => contradiction
  | succ n prev =>
    rw [popTrace, List.mem_append, List.mem_singleton] at mem
    rcases mem with old | rfl
    · exact prev (by omega) old
    · exact reload_grant entry ⟨37 + n, by omega⟩ (by omega) (by omega)

private theorem final_granted {a : Authority} {s : Cpu} (entry : Entry a s)
    {event : Access} (mem : event ∈ finalTrace s) : Granted a s event := by
  simp only [finalTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with (rfl | popped) | rfl
  · exact plain entry 36
  · exact pop_granted entry 6 (by decide) popped
  · exact return_grant entry

private theorem scalar_granted {a : Authority} {s : Cpu} (entry : Entry a s) {pc : Nat}
    (member : pc ∈ scalarSlots) : Granted a s ⟨s.rip + BitVec.ofNat 64 pc, none, none⟩ := by
  obtain ⟨i, fit, get⟩ := List.mem_iff_getElem.mp member
  have all : ∀ i : Fin 28, offsets[i.val + 8]! = scalarSlots[i.val]! := by decide +kernel
  have site := all ⟨i, fit⟩
  have eq : offsets[i + 8]! = pc := by
    rw [site]
    simpa only [getElem!_pos scalarSlots i fit] using get
  rw [← eq]
  exact plain entry ⟨i + 8, by change i < 28 at fit; omega⟩

theorem callee_granted {a : Authority} {s : Cpu} {event : Discv5.LogDistance.X86_64.Access}
    (grant : Discv5.LogDistance.X86_64.Granted a.toAuthority (entered s) event) :
    Granted a s (logAccess event) := by
  obtain ⟨fetch, read⟩ := grant
  refine ⟨.inr fetch, ?_, by simp [Discv5.Bucket.X86_64.logAccess]⟩
  intro addr width equal
  obtain ⟨eight, r, choice, span⟩ := read addr width equal
  refine ⟨eight, ?_⟩
  rcases choice with rfl | rfl | rfl
  · exact ⟨targetId s, .inl rfl, span⟩
  · exact ⟨remoteId s, .inr (.inl rfl), span⟩
  · refine ⟨stack s, .inr (.inr (.inl rfl)), ?_⟩
    intro j hj
    obtain ⟨range, readable⟩ := span j hj
    change (stack s).base.toNat ≤ (addr + BitVec.ofNat 64 j).toNat ∧
      (addr + BitVec.ofNat 64 j).toNat < (stack s).base.toNat + 8 at range
    refine ⟨?_, readable⟩
    change (stack s).base.toNat ≤ (addr + BitVec.ofNat 64 j).toNat ∧
      (addr + BitVec.ofNat 64 j).toNat < (stack s).base.toNat + 64
    omega

theorem execution_grants (callee : Discv5.LogDistance.X86_64.EqualStatement)
    {a : Authority} {s t : Cpu} {trace : List Access} (entry : Entry a s) (run : Execution s t trace) :
    ∀ event ∈ trace, Granted a s event := by
  obtain ⟨child, log, path, ran, _, sites, rfl⟩ := run.decomposition
  intro event member
  simp only [fullTrace, List.append_assoc, List.mem_append] at member
  rcases member with start | childPart | middle | ending
  · exact initial_granted entry start
  · obtain ⟨childEvent, hit, rfl⟩ := List.mem_map.mp childPart
    exact callee_granted ((callee.memorySafety _ _ _ _ (callee_entry entry) ran).1 childEvent hit)
  · obtain ⟨pc, hit, rfl⟩ := List.mem_map.mp middle
    exact scalar_granted entry (sites pc hit)
  · exact final_granted entry ending

end Discv5.LookupDistances.X86_64
