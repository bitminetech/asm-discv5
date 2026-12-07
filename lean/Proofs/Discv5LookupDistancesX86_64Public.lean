import Proofs.Discv5LookupDistancesX86_64Safety

namespace Discv5.LookupDistances.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (prologueTrace prologueEvent spillAddress offset_in read_word_unchanged)

theorem Replay.unique {base stop : Address} {s u v : Cpu} {xs ys : List Access}
    (first : Replay base stop s xs u) (second : Replay base stop s ys v)
    (returned : u.rip = stop) (also : v.rip = stop) : u = v ∧ xs = ys := by
  induction first generalizing v ys with
  | done =>
    cases second with
    | done => exact ⟨rfl, rfl⟩
    | next _ away _ _ => exact False.elim (away returned)
  | next _ away fetched _ prev =>
    cases second with
    | done => exact False.elim (away also)
    | next _ _ alternate rest =>
      cases Option.some.inj (fetched.symm.trans alternate)
      obtain ⟨rfl, rfl⟩ := prev rest returned also
      exact ⟨rfl, rfl⟩

theorem Replay.length_le {base stop : Address} {s u v : Cpu} {partTrace trace : List Access}
    (part : Replay base stop s partTrace u) (whole : Replay base stop s trace v) (returned : v.rip = stop) :
    partTrace.length ≤ trace.length := by
  induction part generalizing v trace with
  | done => simp
  | next _ away fetched _ prev =>
    cases whole with
    | done => exact False.elim (away returned)
    | next _ _ alternate rest =>
      cases Option.some.inj (fetched.symm.trans alternate)
      exact Nat.succ_le_succ (prev rest returned)

theorem execution_of_completed (callee : Discv5.LogDistance.X86_64.EqualStatement)
    {a : Authority} {s t : Cpu} {trace : List Access} (entry : Entry a s) (run : Completed s t trace) : Execution s t trace := by
  obtain ⟨final, events, execution⟩ := execute callee entry
  obtain ⟨rfl, rfl⟩ := run.1.unique execution.completed.1 run.2 execution.completed.2
  exact execution

private theorem prologue_public {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.rsp = t.regs.rsp)
    (n : Nat) : prologueTrace s n = prologueTrace t n := by
  induction n with
  | zero => rfl
  | succ n prev => simp only [prologueTrace, prologueEvent, spillAddress, prev, pc, sp]

private theorem pop_public {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.rsp = t.regs.rsp)
    (n : Nat) : popTrace s n = popTrace t n := by
  induction n with
  | zero => rfl
  | succ n prev => simp only [popTrace, popEvent, spillAddress, prev, pc, sp]

theorem public_ids {s t : Cpu} (shared : SamePublic s t) : targetValue s = targetValue t ∧ remoteValue s = remoteValue t := by
  obtain ⟨_, _, _, _, _, reads⟩ := shared
  constructor <;> simp only [targetValue, remoteValue, Discv5.LogDistance.X86_64.readNodeId]
  · rw [(reads 0 (by decide)).1, (reads 1 (by decide)).1, (reads 2 (by decide)).1, (reads 3 (by decide)).1]
  · rw [(reads 0 (by decide)).2, (reads 1 (by decide)).2, (reads 2 (by decide)).2, (reads 3 (by decide)).2]

private theorem callee_public {a b : Authority} {s t : Cpu} (e1 : Entry a s) (e2 : Entry b t) (shared : SamePublic s t) :
    Discv5.LogDistance.X86_64.SamePublic (entered s) (entered t) := by
  obtain ⟨pc, stackEq, _, target, remote, reads⟩ := shared
  have sp : (entered s).regs.rsp = (entered t).regs.rsp := by
    change spillAddress s 8 = spillAddress t 8
    simp only [spillAddress, stackEq]
  refine ⟨congrArg calleeAddress pc, target, remote, sp, ?_, ?_⟩
  · rw [callee_continuation, callee_continuation, pc]
  · intro i hi
    change
      (Discv5.LogDistance.X86_64.idWord (entered s).mem (targetId s).base i =
        Discv5.LogDistance.X86_64.idWord (entered t).mem (targetId t).base i) ∧
      (Discv5.LogDistance.X86_64.idWord (entered s).mem (remoteId s).base i =
        Discv5.LogDistance.X86_64.idWord (entered t).mem (remoteId t).base i)
    rw [id_word_after_call e1 (.inl rfl) i hi, id_word_after_call e2 (.inl rfl) i hi,
      id_word_after_call e1 (.inr rfl) i hi, id_word_after_call e2 (.inr rfl) i hi]
    exact reads i hi

theorem public_trace (callee : Discv5.LogDistance.X86_64.EqualStatement) {a b : Authority}
    {s t u v : Cpu} {x y : List Access} (e1 : Entry a s) (e2 : Entry b t)
    (shared : SamePublic s t) (left : Execution s u x) (right : Execution t v y) : x = y := by
  obtain ⟨_, logLeft, pathLeft, ranLeft, mathLeft, _, traceLeft⟩ := left.decomposition
  obtain ⟨_, logRight, pathRight, ranRight, mathRight, _, traceRight⟩ := right.decomposition
  have logs := callee.publicTrace _ _ _ _ _ _ _ _ (callee_entry e1) (callee_entry e2)
    (callee_public e1 e2 shared) ranLeft ranRight
  obtain ⟨target, remote⟩ := public_ids shared
  have same : distance s = distance t := by simp only [distance, target, remote]
  rw [same, mathRight] at mathLeft
  have paths := (Option.some.inj mathLeft).symm
  obtain ⟨pc, sp, _⟩ := shared
  rw [traceLeft, traceRight, logs, paths]
  simp only [fullTrace, initialTrace, finalTrace, scalarTrace, prologue_public pc sp, pop_public pc sp,
    invokeTrace, spillAddress, pc, sp]

theorem public_result {s t u v : Cpu} {x y : List Access} (shared : SamePublic s t)
    (left : Execution s u x) (right : Execution t v y) : result u = result v := by
  obtain ⟨target, remote⟩ := public_ids shared
  rw [left.answer, right.answer, target, remote]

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
    exact ⟨same _ entry.targetIdValid rfl (fun _ h => .inr (.inr (.inl h))),
      same _ entry.remoteIdValid rfl (fun _ h => .inr (.inr (.inr (.inl h))))⟩

theorem disjoint_access {a : Authority} {s : Cpu} {event : Access} (writes : List Address)
    (peer : PeerWrites s writes) (grant : Granted a s event) :
    ∃ width, (∀ j < width, event.pc + BitVec.ofNat 64 j ∉ writes) ∧
      (∀ addr n, event.read = some (addr, n) → ∀ j < n, addr + BitVec.ofNat 64 j ∉ writes) ∧
      (∀ addr n, event.write = some (addr, n) → ∀ j < n, addr + BitVec.ofNat 64 j ∉ writes) ∧
      ((∃ site ∈ callerSites, width = site.2.len ∧ event.pc = s.rip + BitVec.ofNat 64 site.1) ∨
       (∃ site ∈ Discv5.LogDistance.X86_64.instructionSites,
          width = site.2.len ∧ event.pc = calleeAddress s.rip + BitVec.ofNat 64 site.1)) := by
  have readSafe addr n (read : event.read = some (addr, n)) j (bound : j < n) : addr + BitVec.ofNat 64 j ∉ writes := by
    intro listed
    apply peer _ listed
    obtain ⟨_, r, whereRead, span⟩ := grant.2.1 addr n read
    have hit := (span j bound).1
    rcases whereRead with rfl | rfl | rfl | rfl
    · exact .inr (.inr (.inl hit))
    · exact .inr (.inr (.inr (.inl hit)))
    · exact .inr (.inr (.inr (.inr (.inl hit))))
    · exact .inr (.inr (.inr (.inr (.inr hit))))
  have writeSafe addr n (write : event.write = some (addr, n)) j (bound : j < n) : addr + BitVec.ofNat 64 j ∉ writes := by
    intro listed
    have inside := ((grant.2.2 addr n write).2 j bound).1
    exact peer _ listed (.inr (.inr (.inr (.inr (.inl inside)))))
  rcases grant.1 with ⟨site, listed, atSite, span⟩ | ⟨site, listed, atSite, span⟩
  · exact ⟨site.2.len, fun i hi hit => peer _ hit (.inl (span i hi).1), readSafe, writeSafe, .inl ⟨site, listed, rfl, atSite⟩⟩
  · exact ⟨site.2.len, fun i hi hit => peer _ hit (.inr (.inl (span i hi).1)), readSafe, writeSafe,
      .inr ⟨site, listed, rfl, atSite⟩⟩

end Discv5.LookupDistances.X86_64
