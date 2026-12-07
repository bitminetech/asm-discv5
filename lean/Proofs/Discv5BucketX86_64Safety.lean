import Proofs.Discv5BucketX86_64Compose

namespace Discv5.Bucket.X86_64

open X86 Discv5.Baseline

private theorem caller_fetch_grant {a : Authority} {s : Cpu} (entry : Entry a s) (i : Fin 20) :
    FetchGrant a s (pcAt s.rip i) := by
  have lengths : ∀ j : Fin 20, offsets[j.val]! + instructions[j.val]!.len ≤ 50 := by decide +kernel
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
  have own : (callerCode s).Contains (pcAt s.rip i + BitVec.ofNat 64 byte) := by
    change (callerCode s).Contains
      ((callerCode s).base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 byte)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact offset_in entry.callerCodeValid (by change offsets[i.val]! + byte < 50; omega)
  exact ⟨own, entry.callerExecutable _ own⟩

private theorem plain {a : Authority} {s : Cpu} (entry : Entry a s) (i : Fin 20) :
    Granted a s ⟨pcAt s.rip i, none, none⟩ :=
  ⟨caller_fetch_grant entry i, by simp, by simp⟩

private theorem spill_grant {a : Authority} {s : Cpu} (entry : Entry a s) (i : Fin 20)
    {n : Nat} (positive : 0 < n) (fit : n ≤ 8) :
    Granted a s ⟨pcAt s.rip i, none, some (spillAddress s n, 8)⟩ := by
  refine ⟨caller_fetch_grant entry i, by simp, ?_⟩
  intro addr width eq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj eq)
  refine ⟨rfl, ?_⟩
  intro j hj
  have inside := slot_inside entry positive fit hj
  exact ⟨inside, entry.stackWritable _ inside⟩

private theorem reload_grant {a : Authority} {s : Cpu} (entry : Entry a s) (i : Fin 20)
    {n : Nat} (positive : 0 < n) (fit : n ≤ 8) :
    Granted a s ⟨pcAt s.rip i, some (spillAddress s n, 8), none⟩ := by
  refine ⟨caller_fetch_grant entry i, ?_, by simp⟩
  intro addr width eq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj eq)
  refine ⟨rfl, stack s, .inr (.inr (.inl rfl)), ?_⟩
  intro j hj
  have inside := slot_inside entry positive fit hj
  exact ⟨inside, entry.stackReadable _ inside⟩

private theorem return_grant {a : Authority} {s : Cpu} (entry : Entry a s) :
    Granted a s ⟨s.rip + 49, some (s.regs.rsp, 8), none⟩ := by
  refine ⟨caller_fetch_grant entry 19, ?_, by simp⟩
  intro addr width eq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj eq)
  refine ⟨rfl, returnSlot s, .inr (.inr (.inr rfl)), ?_⟩
  intro j hj
  have inside := offset_in entry.returnSlotValid hj
  exact ⟨inside, entry.returnReadable _ inside⟩

private theorem push_granted {a : Authority} {s : Cpu} (entry : Entry a s)
    (n : Nat) (fit : n ≤ 6) {event : Access} (mem : event ∈ prologueTrace s n) : Granted a s event := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rw [prologueTrace, List.mem_append, List.mem_singleton] at mem
    rcases mem with old | rfl
    · exact ih (by omega) old
    · exact spill_grant entry ⟨n, by omega⟩ (by omega) (by omega)

theorem head_granted {a : Authority} {s : Cpu} (entry : Entry a s)
    {event : Access} (mem : event ∈ headTrace s) : Granted a s event := by
  simp only [headTrace, List.mem_append, invokeTrace, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with steps | rfl | rfl | rfl
  · exact push_granted entry 6 (by decide) steps
  · exact plain entry 6
  · exact plain entry 7
  · exact spill_grant entry 8 (n := 8) (by decide) (by decide)

private theorem pop_granted {a : Authority} {s : Cpu} (entry : Entry a s)
    (n : Nat) (fit : n ≤ 6) {event : Access} (mem : event ∈ popTrace s n) : Granted a s event := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rw [popTrace, List.mem_append, List.mem_singleton] at mem
    rcases mem with old | rfl
    · exact ih (by omega) old
    · exact reload_grant entry ⟨13 + n, by omega⟩ (by omega) (by omega)

theorem tail_granted {a : Authority} {s : Cpu} (entry : Entry a s)
    {event : Access} (mem : event ∈ tailTrace s) : Granted a s event := by
  simp only [tailTrace, List.mem_append, adjustTrace, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with ((rfl | rfl | rfl | rfl) | popped) | rfl
  · exact plain entry 9
  · exact plain entry 10
  · exact plain entry 11
  · exact plain entry 12
  · exact pop_granted entry 6 (by decide) popped
  · exact return_grant entry

theorem log_granted {a : Authority} {s : Cpu} {event : Discv5.LogDistance.X86_64.Access}
    (grant : Discv5.LogDistance.X86_64.Granted a.toAuthority (entered s) event) :
    Granted a s (logAccess event) := by
  obtain ⟨fetch, read⟩ := grant
  refine ⟨.inr fetch, ?_, by simp [logAccess]⟩
  intro addr width equal
  obtain ⟨eight, r, choice, span⟩ := read addr width equal
  refine ⟨eight, ?_⟩
  rcases choice with rfl | rfl | rfl
  · exact ⟨localId s, .inl rfl, span⟩
  · exact ⟨candidateId s, .inr (.inl rfl), span⟩
  · refine ⟨stack s, .inr (.inr (.inl rfl)), ?_⟩
    intro j hj
    obtain ⟨range, readable⟩ := span j hj
    change (stack s).base.toNat ≤ (addr + BitVec.ofNat 64 j).toNat ∧
      (addr + BitVec.ofNat 64 j).toNat < (stack s).base.toNat + 8 at range
    refine ⟨?_, readable⟩
    change (stack s).base.toNat ≤ (addr + BitVec.ofNat 64 j).toNat ∧
      (addr + BitVec.ofNat 64 j).toNat < (stack s).base.toNat + 64
    omega

end Discv5.Bucket.X86_64
