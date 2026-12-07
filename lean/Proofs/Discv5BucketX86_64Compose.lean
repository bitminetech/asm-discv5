import Proofs.Discv5BucketX86_64Epilogue
import Proofs.Discv5LogDistanceEthLib
import Requirements.Discv5BucketX86_64

set_option maxRecDepth 4000

namespace Discv5.Bucket.X86_64

open X86 Discv5.Baseline

theorem Replay.length_le {base stop : Address} {s a b : Cpu} {part whole : List Access}
    (shorter : Replay base stop s part a) (complete : Replay base stop s whole b) (done : b.rip = stop) :
    part.length ≤ whole.length := by
  induction shorter generalizing b whole with
  | done => simp
  | next _ away fetched _ ih =>
    cases complete with
    | done => exact False.elim (away done)
    | next _ _ alternate rest =>
      cases Option.some.inj (fetched.symm.trans alternate)
      exact Nat.succ_le_succ (ih rest done)

def headTrace (s : Cpu) : List Access := prologueTrace s 6 ++ invokeTrace s

def tailTrace (s : Cpu) : List Access :=
  adjustTrace s ++ popTrace s 6 ++ [⟨s.rip + 49, some (s.regs.rsp, 8), none⟩]

def callTrace (s : Cpu) (inner : List Discv5.LogDistance.X86_64.Access) : List Access :=
  headTrace s ++ inner.map logAccess ++ tailTrace s

theorem total_length (s : Cpu) (inner : List Discv5.LogDistance.X86_64.Access) :
    (callTrace s inner).length = 20 + inner.length := by
  simp only [callTrace, List.length_append, List.length_map, show (headTrace s).length = 9 by rfl,
    show (tailTrace s).length = 11 by rfl]
  omega

theorem after_call {a : Authority} {s c : Cpu} {events : List Discv5.LogDistance.X86_64.Access}
    (callee : Discv5.LogDistance.X86_64.EqualStatement) (entry : Entry a s)
    (run : Discv5.LogDistance.X86_64.Completed (entered s) c events) :
    AfterCall s c := by
  obtain ⟨returned, sp, live, kept⟩ := callee.abi _ _ _ _ (log_entry entry) run
  have memory := (callee.memorySafety _ _ _ _ (log_entry entry) run).2
  refine ⟨returned.trans (callee_continuation s), live, ?_, memory, ?_⟩
  · exact sp.trans (reopened_stack s)
  · intro i hi
    have which : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases which with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (congrArg (fun u : Cpu => u.regs.rbx) kept).symm
    · exact (congrArg (fun u : Cpu => u.regs.rbp) kept).symm
    · exact (congrArg (fun u : Cpu => u.regs.r12) kept).symm
    · exact (congrArg (fun u : Cpu => u.regs.r13) kept).symm
    · exact (congrArg (fun u : Cpu => u.regs.r14) kept).symm
    · exact (congrArg (fun u : Cpu => u.regs.r15) kept).symm

private theorem callee_nonzero (site : Nat × Instr)
    (mem : site ∈ Discv5.LogDistance.X86_64.instructionSites) : 0 < site.2.len := by
  have all : (Discv5.LogDistance.X86_64.instructionSites.all
      (fun pair => decide (0 < pair.2.len))) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all site mem)

theorem callee_pc {a : Authority} {s : Cpu} {event : Discv5.LogDistance.X86_64.Access}
    (grant : Discv5.LogDistance.X86_64.Granted a.toAuthority (entered s) event) :
    (calleeCode s).Contains event.1 := by
  obtain ⟨site, member, _, span⟩ := grant.1
  have here := (span 0 (callee_nonzero site member)).1
  change (calleeCode s).Contains (event.1 + 0#64) at here
  simpa only [BitVec.add_zero] using here

theorem assembled {a : Authority} {s c : Cpu} {events : List Discv5.LogDistance.X86_64.Access}
    (callee : Discv5.LogDistance.X86_64.EqualStatement) (entry : Entry a s)
    (run : Discv5.LogDistance.X86_64.Completed (entered s) c events) :
    Completed s (finished s c) (callTrace s events) := by
  have post := after_call callee entry run
  have grants := (callee.memorySafety _ _ _ _ (log_entry entry) run).1
  have inside : ∀ event ∈ events, (calleeCode s).Contains event.1 := fun event seen =>
    callee_pc (s := s) (a := a) (grants event seen)
  have head : Replay s.rip (continuation s) s (headTrace s) (entered s) :=
    (pushes entry 6 (by decide)).append (invoke entry)
  have inner := inline_log_replay entry run.1 inside
  have tail : Replay s.rip (continuation s) c (tailTrace s) (finished s c) :=
    ((adjust entry post).append (pops entry post 6 (by decide))).append (cleaned_return entry post)
  exact ⟨(head.append inner).append tail, rfl⟩

theorem completion {a : Authority} {s : Cpu} (callee : Discv5.LogDistance.X86_64.EqualStatement) (entry : Entry a s) :
    ∃ c log, Discv5.LogDistance.X86_64.Completed (entered s) c log ∧ log.length ≤ 40 ∧
      Completed s (finished s c) (callTrace s log) := by
  obtain ⟨c, log, run, bound, _⟩ := callee.termination _ _ (log_entry entry)
  exact ⟨c, log, run, bound, assembled callee entry run⟩

theorem written_id_word {a : Authority} {s : Cpu} (entry : Entry a s)
    {r : Region} (loan : r = localId s ∨ r = candidateId s) (i : Nat) (fit : i < 4) :
    Discv5.LogDistance.X86_64.idWord (entered s).mem r.base i =
      Discv5.LogDistance.X86_64.idWord s.mem r.base i := by
  unfold Discv5.LogDistance.X86_64.idWord
  apply congrArg (Value.bswap .q)
  apply read_word_unchanged
  intro j hj
  apply call_memory_outside entry
  intro hit
  have valid : r.Valid := by rcases loan with rfl | rfl; exact entry.localIdValid; exact entry.candidateIdValid
  have len : r.size = 32 := by rcases loan with rfl | rfl <;> rfl
  have within := offset_in valid (i := 8 * i + j) (by rw [len]; omega)
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at within
  rcases loan with rfl | rfl
  · exact (entry.stackSeparate _ hit).2.2.1 within
  · exact (entry.stackSeparate _ hit).2.2.2.1 within

theorem finished_value {a : Authority} {s c : Cpu} {events : List Discv5.LogDistance.X86_64.Access}
    (callee : Discv5.LogDistance.X86_64.EqualStatement) (entry : Entry a s)
    (run : Discv5.LogDistance.X86_64.Completed (entered s) c events) :
    (finished s c).regs.rax = BitVec.ofNat 64 (reference (localValue s) (candidateValue s)) := by
  have answer := callee.reference _ _ _ _ (log_entry entry) run
  change c.regs.rax = BitVec.ofNat 64 (Discv5.LogDistance.reference
    (Discv5.LogDistance.X86_64.readNodeId (entered s).mem (localId s).base)
    (Discv5.LogDistance.X86_64.readNodeId (entered s).mem (candidateId s).base)) at answer
  unfold Discv5.LogDistance.X86_64.readNodeId at answer
  rw [written_id_word entry (.inl rfl) 0 (by decide), written_id_word entry (.inl rfl) 1 (by decide),
    written_id_word entry (.inl rfl) 2 (by decide), written_id_word entry (.inl rfl) 3 (by decide),
    written_id_word entry (.inr rfl) 0 (by decide), written_id_word entry (.inr rfl) 1 (by decide),
    written_id_word entry (.inr rfl) 2 (by decide), written_id_word entry (.inr rfl) 3 (by decide)] at answer
  change BitVec.ofNat 64 (c.regs.rax.toNat - 240) = _
  rw [answer, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  · rfl
  · exact Nat.lt_of_le_of_lt (Discv5.LogDistance.reference_le_256 _ _) (by decide : 256 < 2^64)

theorem finished_frame {a : Authority} {s c : Cpu} {events : List Discv5.LogDistance.X86_64.Access}
    (callee : Discv5.LogDistance.X86_64.EqualStatement) (entry : Entry a s)
    (run : Discv5.LogDistance.X86_64.Completed (entered s) c events) :
    frameState (finished s c) = frameState s := by
  have ⟨_, _, _, kept⟩ := callee.abi _ _ _ _ (log_entry entry) run
  have frame := congrArg frameState kept.symm
  exact frame

end Discv5.Bucket.X86_64
