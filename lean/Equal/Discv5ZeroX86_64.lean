import Requirements.Discv5ZeroX86_64
import Proofs.Discv5ZeroX86_64

namespace Discv5.Zero.X86_64

open X86 Discv5.Baseline

private theorem contains_offset (r : Region) (valid : r.Valid) {i : Nat} (bound : i < r.size) :
    r.Contains (r.base + BitVec.ofNat 64 i) := by
  change r.base.toNat + r.size ≤ 2 ^ 64 at valid
  simp only [Region.Contains, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : r.base.toNat + i < 2 ^ 64)]
  omega

private theorem witness {grant : Grants} {s : Cpu} (entry : Entry grant s) :
    Completed s (afterCall s) (callTrace s.rip s.regs.rdi s.regs.rsp s.regs.rsi.toNat) := by
  have sites : ∀ offset ∈ offsets, offset < image.length := by decide +kernel
  refine ⟨replay s entry.live entry.forward entry.loaded entry.linkCanonical ?_ ?_ ?_, rfl⟩
  · intro offset member equal
    change continuation s = (codeExtent s).base + BitVec.ofNat 64 offset at equal
    exact entry.outside (equal ▸ contains_offset (codeExtent s) entry.codeValid (sites offset member))
  · intro i hi j hj equal
    have output := contains_offset (outputExtent s) entry.outputValid hi
    exact entry.separateCode _ (contains_offset (codeExtent s) entry.codeValid hj) (equal.symm ▸ output)
  · intro i hi j hj equal
    have output := contains_offset (outputExtent s) entry.outputValid hi
    exact entry.separateReturn _ (contains_offset (returnSlot s) entry.returnSlotValid hj) (equal.symm ▸ output)

private theorem canonical_run {grant : Grants} {s t : Cpu} {trace : List Observation}
    (entry : Entry grant s) (completed : Completed s t trace) :
    t = afterCall s ∧ trace = callTrace s.rip s.regs.rdi s.regs.rsp s.regs.rsi.toNat := by
  have actual := witness entry
  exact completed.1.unique actual.1 completed.2 actual.2

private theorem instruction_granted {g : Grants} {s : Cpu} (entry : Entry g s)
    {offset width : Nat} (bound : offset + width ≤ image.length) :
    ∀ i < width, (codeExtent s).Contains (s.rip + BitVec.ofNat 64 offset + BitVec.ofNat 64 i) ∧
      g.executable (s.rip + BitVec.ofNat 64 offset + BitVec.ofNat 64 i) := by
  intro i hi
  have located := contains_offset (codeExtent s) entry.codeValid
    (show offset + i < image.length by omega)
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at located
  exact ⟨located, (entry.codeGranted _ located).1⟩

private theorem noData {g : Grants} {s : Cpu} (entry : Entry g s)
    {offset width : Nat} (bound : offset + width ≤ image.length) :
    Granted g s ⟨s.rip + BitVec.ofNat 64 offset, width, none, none⟩ := by
  refine ⟨instruction_granted entry bound, ?_, ?_⟩ <;> intros <;> contradiction

private theorem writeData {g : Grants} {s : Cpu} (entry : Entry g s)
    {i : Nat} (hi : i < s.regs.rsi.toNat) :
    Granted g s ⟨s.rip + 5, 2, none, some (s.regs.rdi + BitVec.ofNat 64 i)⟩ := by
  refine ⟨instruction_granted entry (offset := 5) (width := 2) (by decide +kernel), ?_, ?_⟩
  · intros
    contradiction
  · intro address equal
    cases Option.some.inj equal
    have located := contains_offset (outputExtent s) entry.outputValid hi
    exact ⟨located, (entry.outputGranted _ located).1⟩

private theorem retData {g : Grants} {s : Cpu} (entry : Entry g s) :
    Granted g s ⟨s.rip + 10, 1, some (s.regs.rsp, 8), none⟩ := by
  refine ⟨instruction_granted entry (offset := 10) (width := 1) (by decide +kernel), ?_, ?_⟩
  · intro address width equal
    injection equal with pair
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj pair
    refine ⟨rfl, rfl, fun i hi => ?_⟩
    have located := contains_offset (returnSlot s) entry.returnSlotValid hi
    exact ⟨located, (entry.returnGranted _ located).1⟩
  · intros
    contradiction

private theorem granted_trace {g : Grants} {s : Cpu} (entry : Entry g s) {event : Observation}
    (member : event ∈ callTrace s.rip s.regs.rdi s.regs.rsp s.regs.rsi.toNat) : Granted g s event := by
  simp only [callTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    writeTrace, List.mem_map, List.mem_range] at member
  rcases member with ((rfl | rfl) | ⟨i, hi, rfl⟩) | (rfl | rfl | rfl)
  · simpa using noData entry (offset := 0) (width := 3) (by decide +kernel)
  · exact noData entry (offset := 3) (width := 2) (by decide +kernel)
  · exact writeData entry hi
  · exact noData entry (offset := 5) (width := 2) (by decide +kernel)
  · exact noData entry (offset := 7) (width := 3) (by decide +kernel)
  · exact retData entry

private theorem outside_preserved {g : Grants} {s : Cpu} (entry : Entry g s) {a : Val}
    (outside : ¬(outputExtent s).Contains a) : (afterCall s).mem.read a = s.mem.read a := by
  change (fill s.mem s.regs.rdi s.regs.rsi.toNat).read a = s.mem.read a
  rw [fillReference s.mem s.regs.rdi a s.regs.rsi.toNat entry.outputValid]
  exact if_neg outside

private theorem disjoint_observation {g : Grants} {s : Cpu} {event : Observation}
    (grant : Granted g s event) {a : Val} (outside : Outside s a) : DisjointAccess a event := by
  refine ⟨fun i hi eq => ?_, fun addr n read i hi eq => ?_, fun eq => ?_⟩
  · exact outside.1 (eq ▸ (grant.1 i hi).1)
  · obtain ⟨_, _, bytes⟩ := grant.2.1 _ _ read
    exact outside.2.1 (eq ▸ (bytes i hi).1)
  · exact outside.2.2 (grant.2.2 a eq).1

private theorem public_events {ga gb : Grants} {a b af bf : Cpu} {ta tb : List Observation}
    (ea : Entry ga a) (eb : Entry gb b) (same : PublicEq a b)
    (left : Completed a af ta) (right : Completed b bf tb) : ta = tb := by
  rw [(canonical_run ea left).2, (canonical_run eb right).2]
  rcases same with ⟨pc, dst, n, sp, _⟩
  rw [pc, dst, n, sp]

theorem verified : Discv5.Baseline.Equal requirements where
  reference := by
    intro g s t trace entry completed
    rw [(canonical_run entry completed).1]
    refine ⟨rfl, fun a => ?_⟩
    exact fillReference s.mem s.regs.rdi a s.regs.rsi.toNat entry.outputValid
  abi := by
    intro g s t trace entry completed
    rw [(canonical_run entry completed).1]
    exact ⟨rfl, rfl, rfl⟩
  memorySafety := by
    intro g s t trace entry completed
    obtain ⟨rfl, rfl⟩ := canonical_run entry completed
    exact ⟨fun _ => granted_trace entry, fun _ => outside_preserved entry⟩
  termination := by
    intro g s entry
    have complete := witness entry
    refine ⟨⟨_, _, complete, entry.live, callTrace_length _ _ _ _⟩, fun t events run => ?_⟩
    obtain ⟨tail, h, remaining⟩ := complete.1.prefix complete.2 run
    constructor
    · cases remaining with
      | done => exact entry.live
      | next live _ _ _ => exact live
    · rw [← callTrace_length s.rip s.regs.rdi s.regs.rsp s.regs.rsi.toNat, h, List.length_append]
      omega
  concurrency := by
    intro g s t trace entry run address outside
    have completed := witness entry
    obtain ⟨tail, decomposed, _⟩ := completed.1.prefix completed.2 run
    have avoids : ∀ event ∈ trace, DisjointAccess address event := by
      intro event member
      have inCall := decomposed.symm ▸ List.mem_append_left tail member
      exact disjoint_observation (granted_trace entry inCall) outside
    exact ⟨avoids, run.outside_preserved address (fun e he => (avoids e he).2.2)⟩
  publicTrace := fun _ _ _ _ _ _ _ _ ea eb same left right => public_events ea eb same left right
  disclosure := by
    intro ga gb a b af bf ta tb ea eb same left right
    have timing := public_events ea eb same left right
    obtain ⟨rfl, _⟩ := canonical_run ea left
    obtain ⟨rfl, _⟩ := canonical_run eb right
    rcases same with ⟨_, dst, n, _, _⟩
    refine ⟨by change returnPointer a.regs.rdi a.regs.rsi.toNat =
                       returnPointer b.regs.rdi b.regs.rsi.toNat; rw [dst, n], timing, ?_⟩
    intro address inside
    change (fill a.mem a.regs.rdi a.regs.rsi.toNat).read address =
      (fill b.mem b.regs.rdi b.regs.rsi.toNat).read address
    rw [fillReference a.mem a.regs.rdi address a.regs.rsi.toNat ea.outputValid,
      fillReference b.mem b.regs.rdi address b.regs.rsi.toNat eb.outputValid]
    change a.regs.rdi.toNat ≤ address.toNat ∧ address.toNat < a.regs.rdi.toNat + a.regs.rsi.toNat at inside
    rw [← dst, ← n]
    simp only [reference, if_pos inside]
  timing := fun model _ _ _ _ _ _ _ _ ea eb same left right =>
    congrArg (time model) (public_events ea eb same left right)
  effects := by
    constructor
    · intro i member
      simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl <;> simp
    · intro g s t trace entry completed
      rw [(canonical_run entry completed).1]
      exact ⟨entry.live, rfl, rfl⟩

end Discv5.Zero.X86_64

theorem X86_64.discv5_zero.equal : Discv5.Baseline.Equal Discv5.Zero.X86_64.requirements :=
  Discv5.Zero.X86_64.verified
