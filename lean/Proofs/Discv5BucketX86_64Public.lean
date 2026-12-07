import Proofs.Discv5BucketX86_64Safety

namespace Discv5.Bucket.X86_64

open X86 Discv5.Baseline

private theorem prologue_public {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.rsp = t.regs.rsp)
    (n : Nat) : prologueTrace s n = prologueTrace t n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [prologueTrace, prologueEvent, spillAddress, ih, pc, sp]

private theorem pop_public {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.rsp = t.regs.rsp)
    (n : Nat) : popTrace s n = popTrace t n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [popTrace, popEvent, spillAddress, ih, pc, sp]

theorem head_public {s t : Cpu} (shared : SamePublic s t) : headTrace s = headTrace t := by
  obtain ⟨pc, sp, _⟩ := shared
  simp only [headTrace, prologue_public pc sp, invokeTrace, spillAddress, pc, sp]

theorem tail_public {s t : Cpu} (shared : SamePublic s t) : tailTrace s = tailTrace t := by
  obtain ⟨pc, sp, _⟩ := shared
  simp only [tailTrace, pop_public pc sp, adjustTrace, pc, sp]

theorem log_public {a b : Authority} {s t : Cpu} (e1 : Entry a s) (e2 : Entry b t) (shared : SamePublic s t) :
    Discv5.LogDistance.X86_64.SamePublic (entered s) (entered t) := by
  obtain ⟨pc, stackSame, _, src, peer, reads⟩ := shared
  have sp : (entered s).regs.rsp = (entered t).regs.rsp := by
    change spillAddress s 8 = spillAddress t 8
    simp only [spillAddress, stackSame]
  refine ⟨congrArg target pc, src, peer, sp, ?_, ?_⟩
  · rw [callee_continuation, callee_continuation, pc]
  · intro i hi
    change
      (Discv5.LogDistance.X86_64.idWord (entered s).mem (localId s).base i =
        Discv5.LogDistance.X86_64.idWord (entered t).mem (localId t).base i) ∧
      (Discv5.LogDistance.X86_64.idWord (entered s).mem (candidateId s).base i =
        Discv5.LogDistance.X86_64.idWord (entered t).mem (candidateId t).base i)
    rw [written_id_word e1 (.inl rfl) i hi, written_id_word e2 (.inl rfl) i hi,
      written_id_word e1 (.inr rfl) i hi, written_id_word e2 (.inr rfl) i hi]
    exact reads i hi

theorem public_trace (callee : Discv5.LogDistance.X86_64.EqualStatement) {a b : Authority}
    {s t u v : Cpu} {x y : List Access} (e1 : Entry a s) (e2 : Entry b t)
    (shared : SamePublic s t) (left : Completed s u x) (right : Completed t v y) : x = y := by
  obtain ⟨c, p, completedS, _, witnessS⟩ := completion callee e1
  obtain ⟨d, q, completedT, _, witnessT⟩ := completion callee e2
  have logs := callee.publicTrace _ _ _ _ _ _ _ _ (log_entry e1) (log_entry e2)
    (log_public e1 e2 shared) completedS completedT
  have one := (left.1.unique witnessS.1 left.2 witnessS.2).2
  have two := (right.1.unique witnessT.1 right.2 witnessT.2).2
  rw [one, two, callTrace, callTrace, head_public shared, tail_public shared, logs]

theorem public_ids {s t : Cpu} (shared : SamePublic s t) :
    localValue s = localValue t ∧ candidateValue s = candidateValue t := by
  obtain ⟨_, _, _, _, _, reads⟩ := shared
  constructor <;> simp only [localValue, candidateValue, Discv5.LogDistance.X86_64.readNodeId]
  · rw [(reads 0 (by decide)).1, (reads 1 (by decide)).1, (reads 2 (by decide)).1, (reads 3 (by decide)).1]
  · rw [(reads 0 (by decide)).2, (reads 1 (by decide)).2, (reads 2 (by decide)).2, (reads 3 (by decide)).2]

theorem peer_public {a : Authority} {s : Cpu} (entry : Entry a s) {other : Mem} (stable : StableLoan s other) :
    SamePublic s {s with mem := other} := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, ?_⟩
  · apply read_word_unchanged
    intro i hi
    exact (stable _ (.inr (.inr (.inr (.inr (.inr (offset_in entry.returnSlotValid hi))))))).symm
  · intro i hi
    have same (r : Region) (valid : r.Valid) (size : r.size = 32)
        (holds : ∀ address, r.Contains address → Protected s address) :
        Discv5.LogDistance.X86_64.idWord s.mem r.base i = Discv5.LogDistance.X86_64.idWord other r.base i := by
      unfold Discv5.LogDistance.X86_64.idWord
      apply congrArg (Value.bswap .q)
      apply read_word_unchanged
      intro j hj
      apply (stable _ ?_).symm
      apply holds
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact offset_in valid (by rw [size]; omega)
    exact ⟨same _ entry.localIdValid rfl (fun _ h => .inr (.inr (.inl h))),
      same _ entry.candidateIdValid rfl (fun _ h => .inr (.inr (.inr (.inl h))))⟩

end Discv5.Bucket.X86_64
