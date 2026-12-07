import Proofs.Discv5CopyX86_64Concurrency

namespace Discv5.Copy.X86_64
open X86 Discv5.Baseline

private theorem contains_offset (r : Region) (valid : r.Valid) {i : Nat} (bound : i < r.size) :
    r.Contains (r.base + BitVec.ofNat 64 i) := by
  change r.base.toNat + r.size ≤ 2 ^ 64 at valid
  simp only [Region.Contains, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : r.base.toNat + i < 2 ^ 64)]
  omega

private theorem witness {g : Grants} {s : Cpu} (entry : Entry g s) :
    Completed s (afterCall s) (callTrace s.rip s.regs.rdi s.regs.rsi s.regs.rsp s.regs.rdx.toNat) := by
  have sites : ∀ offset ∈ offsets, offset < Image.x86_64.length := by decide +kernel
  refine ⟨replay s entry.live entry.dfClear entry.loaded entry.canonicalReturn ?_ ?_ ?_ ?_, rfl⟩
  · intro offset member equal
    change continuation s = (code s).base + BitVec.ofNat 64 offset at equal
    exact entry.externalReturn (equal ▸ contains_offset (code s) entry.codeValid (sites offset member))
  · intro i hi j hj equal
    exact entry.separateCode _ (contains_offset (code s) entry.codeValid hj)
      (equal.symm ▸ contains_offset (destination s) entry.destinationValid hi)
  · intro i hi j hj equal
    exact entry.separateStack _ (contains_offset (stack s) entry.stackValid hj)
      (equal.symm ▸ contains_offset (destination s) entry.destinationValid hi)
  · intro i hi j hj equal
    exact entry.separate _ (contains_offset (source s) entry.sourceValid hj)
      (equal.symm ▸ contains_offset (destination s) entry.destinationValid hi)

private theorem canonical_run {g : Grants} {s t : Cpu} {trace : List Observation}
    (entry : Entry g s) (completed : Completed s t trace) :
    t = afterCall s ∧ trace = callTrace s.rip s.regs.rdi s.regs.rsi s.regs.rsp s.regs.rdx.toNat :=
  completed.1.unique (witness entry).1 completed.2 (witness entry).2

private theorem read_written (m : Mem) (dst : Val) (bytes : List (BitVec 8))
    (valid : bytes.length ≤ 2 ^ 64) : readBytes (writeBytes m dst bytes) dst bytes.length = bytes := by
  induction bytes generalizing m dst with
  | nil => rfl
  | cons b rest ih =>
    have head := writeBytes_frame (m.write dst b) (dst + 1) dst rest
    have apart (i : Nat) (hi : i < rest.length) : dst ≠ (dst + 1#64) + BitVec.ofNat 64 i := by
      intro equal
      rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add] at equal
      have eq : (0#64) = BitVec.ofNat 64 (1 + i) := by
        exact (BitVec.add_right_inj dst).mp (by simpa only [BitVec.add_zero] using equal)
      have natural := congrArg BitVec.toNat eq
      simp only [BitVec.toNat_ofNat] at natural
      simp only [List.length_cons] at valid
      rw [Nat.mod_eq_of_lt (by omega)] at natural
      omega
    simp only [List.length_cons, writeBytes, readBytes, head apart, Mem.read_write_same, List.cons.injEq]
    exact ⟨True.intro, ih _ _ (by simp only [List.length_cons] at valid; omega)⟩

private theorem instruction_granted {g : Grants} {s : Cpu} (entry : Entry g s)
    {offset width : Nat} (bound : offset + width ≤ Image.x86_64.length) :
    ∀ i < width, (code s).Contains (s.rip + BitVec.ofNat 64 offset + BitVec.ofNat 64 i) ∧
      g.executable (s.rip + BitVec.ofNat 64 offset + BitVec.ofNat 64 i) := by
  intro i hi
  have located := contains_offset (code s) entry.codeValid
    (show offset + i < Image.x86_64.length by omega)
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at located
  exact ⟨located, entry.codeGrant _ located⟩

private theorem noData {g : Grants} {s : Cpu} (entry : Entry g s)
    {offset width : Nat} (bound : offset + width ≤ Image.x86_64.length) :
    Granted g s ⟨s.rip + BitVec.ofNat 64 offset, width, none, none⟩ := by
  refine ⟨instruction_granted entry bound, ?_, ?_⟩ <;> intros <;> contradiction

private theorem copyData {g : Grants} {s : Cpu} (entry : Entry g s)
    {i : Nat} (hi : i < s.regs.rdx.toNat) :
    Granted g s ⟨s.rip + 3, 2, some (s.regs.rsi + BitVec.ofNat 64 i, 1), some (s.regs.rdi + BitVec.ofNat 64 i)⟩ := by
  refine ⟨instruction_granted entry (offset := 3) (width := 2) (by decide +kernel), ?_, ?_⟩
  · intro address width equal j hj
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj equal)
    have jzero : j = 0 := by omega
    subst j
    have located := contains_offset (source s) entry.sourceValid hi
    simpa using And.intro (Or.inl located : (source s).Contains _ ∨ (stack s).Contains _) (entry.sourceGrant _ located)
  · intro address equal
    cases Option.some.inj equal
    have located := contains_offset (destination s) entry.destinationValid hi
    exact ⟨located, entry.destinationGrant _ located⟩

private theorem retData {g : Grants} {s : Cpu} (entry : Entry g s) :
    Granted g s ⟨s.rip + 8, 1, some (s.regs.rsp, 8), none⟩ := by
  refine ⟨instruction_granted entry (offset := 8) (width := 1) (by decide +kernel), ?_, ?_⟩
  · intro address width equal i hi
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj equal)
    have located := contains_offset (stack s) entry.stackValid hi
    exact ⟨Or.inr located, entry.stackGrant _ located⟩
  · intros
    contradiction

private theorem granted_trace {g : Grants} {s : Cpu} (entry : Entry g s) {event : Observation}
    (member : event ∈ callTrace s.rip s.regs.rdi s.regs.rsi s.regs.rsp s.regs.rdx.toNat) : Granted g s event := by
  simp only [callTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    copyTrace, List.mem_map, List.mem_range] at member
  rcases member with (rfl | ⟨i, hi, rfl⟩) | (rfl | rfl | rfl)
  · simpa using noData entry (offset := 0) (width := 3) (by decide +kernel)
  · exact copyData entry hi
  · exact noData entry (offset := 3) (width := 2) (by decide +kernel)
  · exact noData entry (offset := 5) (width := 3) (by decide +kernel)
  · exact retData entry

private theorem public_events {ga gb : Grants} {a b af bf : Cpu} {ta tb : List Observation}
    (ea : Entry ga a) (eb : Entry gb b) (same : PublicEq a b)
    (left : Completed a af ta) (right : Completed b bf tb) : ta = tb := by
  rw [(canonical_run ea left).2, (canonical_run eb right).2, same.pc, same.dst, same.src, same.sp, same.size]

private theorem copied {g : Grants} {s t : Cpu} {trace : List Observation}
    (entry : Entry g s) (completed : Completed s t trace) :
    readBytes t.mem s.regs.rdi s.regs.rdx.toNat = readBytes s.mem s.regs.rsi s.regs.rdx.toNat := by
  rw [(canonical_run entry completed).1]
  let bytes := readBytes s.mem s.regs.rsi s.regs.rdx.toNat
  have length : bytes.length = s.regs.rdx.toNat := readBytes_length _ _ _
  change readBytes (writeBytes s.mem s.regs.rdi bytes) s.regs.rdi s.regs.rdx.toNat = bytes
  have valid : bytes.length ≤ 2 ^ 64 := by rw [length]; exact Nat.le_of_lt s.regs.rdx.isLt
  exact (congrArg (readBytes (writeBytes s.mem s.regs.rdi bytes) s.regs.rdi) length.symm).trans
    (read_written _ _ _ valid)

theorem verified : Discv5.Baseline.Equal requirements where
  reference := by
    intro g s t trace entry completed
    exact ⟨copied entry completed, (canonical_run entry completed).1 ▸ rfl⟩
  abi := by
    intro g s t trace entry completed
    rw [(canonical_run entry completed).1]
    exact ⟨rfl, rfl, rfl⟩
  memorySafety := by
    intro g s t trace entry completed
    obtain ⟨rfl, rfl⟩ := canonical_run entry completed
    refine ⟨fun _ => granted_trace entry, fun a outside => ?_⟩
    apply writeBytes_frame
    intro i inside equal
    rw [readBytes_length] at inside
    exact outside (equal.symm ▸ contains_offset (destination s) entry.destinationValid inside)
  termination := by
    intro g s entry
    have len : (callTrace s.rip s.regs.rdi s.regs.rsi s.regs.rsp s.regs.rdx.toNat).length =
        s.regs.rdx.toNat + 4 := by simp [callTrace, copyTrace]
    refine ⟨⟨_, _, witness entry, entry.live, len⟩, ?_, ?_⟩
    · intro t trace completed
      exact ⟨(canonical_run entry completed).1 ▸ entry.live, (canonical_run entry completed).2 ▸ len⟩
    · intro t trace partialRun
      have run := witness entry
      obtain ⟨rest, splitTrace, remaining⟩ := run.1.prefix run.2 partialRun
      constructor
      · cases remaining with
        | done => exact entry.live
        | next live _ _ _ => exact live
      · rw [← len, splitTrace, List.length_append]
        omega
  concurrency := by
    intro g s t trace entry completed mid before after preRun suffix splitTrace a b outside
    have allowed (e : Observation) (member : e ∈ after) : Granted g s e :=
      granted_trace entry ((canonical_run entry completed).2 ▸ splitTrace.symm ▸ List.mem_append_right before member)
    apply suffix_peer suffix (preRun.forward entry.dfClear) a b
    · intro i hi eq
      exact outside.1 (eq ▸ contains_offset (code s) entry.codeValid hi)
    · intro e he p n obs i hi eq
      rcases (allowed _ he).2.1 _ _ obs _ hi |>.1 with src | stk
      · exact outside.2.1 (eq ▸ src)
      · exact outside.2.2.1 (eq ▸ stk)
    · intro e he p obs eq
      exact outside.2.2.2 (eq.symm ▸ (allowed _ he).2.2 _ obs |>.1)
    · exact ⟨rfl, fun _ => rfl⟩
  publicTrace := fun _ _ _ _ _ _ _ _ ea eb same left right =>
    ⟨public_events ea eb same left right, left.2.trans (same.ret.trans right.2.symm)⟩
  disclosure := fun _ _ _ _ _ _ _ _ ea eb _ dataEq left right =>
    (copied ea left).trans (dataEq.trans (copied eb right).symm)
  timing := fun charge _ _ _ _ _ _ _ _ ea eb same left right =>
    congrArg (time charge) (public_events ea eb same left right)
  effects := by
    constructor
    · intro i member
      simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl <;> simp
    · intro g s t trace entry completed
      rw [(canonical_run entry completed).1]
      exact ⟨entry.live, rfl, rfl⟩

end Discv5.Copy.X86_64

theorem X86_64.discv5_copy.equal : Discv5.Baseline.Equal Discv5.Copy.X86_64.requirements :=
  Discv5.Copy.X86_64.verified
