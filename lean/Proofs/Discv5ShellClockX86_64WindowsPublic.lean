import Proofs.Discv5ShellClockX86_64WindowsTrace

namespace Discv5.ShellClock.X86_64.Windows
open X86 Discv5.Baseline
open Discv5.ShellNow.X86_64.Windows (Grants Completion)
open Discv5.Bucket.X86_64 (spillAddress)
set_option maxRecDepth 5000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

theorem before_public {g h : Grants} {ca ra cb rb : Val} {s u : Cpu} (left : Entry g ca ra s) (right : Entry h cb rb u)
    (pc : s.rip = u.rip) (sp : s.regs.rsp = u.regs.rsp) : beforeExpected s = beforeExpected u := by
  have f := prepared_facts left
  have k := prepared_facts right
  have o6 (q : Cpu) : observe (afterPush q 6) (instruction 6) = ⟨(afterPush q 6).rip, 4, none, none, none⟩ := rfl
  have o7 (q : Cpu) : observe (allocated q) (instruction 7) = ⟨(allocated q).rip, 3, none, none, none⟩ := rfl
  have o8 (q : Cpu) : observe (savedOutput q) (instruction 8) = ⟨(savedOutput q).rip, 5, none, none, none⟩ := rfl
  simp only [beforeExpected, o6, o7, o8]
  have p6 : (afterPush s 6).rip = (afterPush u 6).rip := by change s.rip + _ = u.rip + _; rw [pc]
  have p7 : (allocated s).rip = (allocated u).rip := by change s.rip + 14#64 = u.rip + 14#64; rw [pc]
  have p8 : (savedOutput s).rip = (savedOutput u).rip := by rw [f.2.2.2.2.1, k.2.2.2.2.1]; simp [pcAt, pc]
  rw [p6, p7, p8]
  simp [prologueTrace, prologueEvent, spillAddress, pc, sp]

theorem touched_public (base : Val) (x y : List UInt8) (length : x.length = y.length) :
    x.zipIdx.map (fun (_, n) => base + 8#64 + BitVec.ofNat 64 n) =
      y.zipIdx.map (fun (_, n) => base + 8#64 + BitVec.ofNat 64 n) := by
  have xs : x.zipIdx.map (fun (_, n) => base + 8#64 + BitVec.ofNat 64 n) =
      (x.zipIdx.map Prod.snd).map (fun n => base + 8#64 + BitVec.ofNat 64 n) := by rw [List.map_map]; congr 1
  have ys : y.zipIdx.map (fun (_, n) => base + 8#64 + BitVec.ofNat 64 n) =
      (y.zipIdx.map Prod.snd).map (fun n => base + 8#64 + BitVec.ofNat 64 n) := by rw [List.map_map]; congr 1
  rw [xs, ys, List.zipIdx_map_snd, List.zipIdx_map_snd, length]


theorem after_public {s u : Cpu} {ra rb : Val} {r q : RandomCompletion}
    (pc : s.rip = u.rip) (sp : s.regs.rsp = u.regs.rsp) (dest : output s = output u) (api : ra = rb)
    (length : r.bytes.length = q.bytes.length) (homes : r.homeWrites.map Prod.fst = q.homeWrites.map Prod.fst)
    (success : r.status = 0 ↔ q.status = 0) : afterExpected s ra r = afterExpected u rb q := by
  have touched := touched_public (output u) r.bytes q.bytes length
  have home : r.homeWrites.map (fun (i, _) => u.regs.rsp - 88 + BitVec.ofNat 64 i.val) =
      q.homeWrites.map (fun (i, _) => u.regs.rsp - 88 + BitVec.ofNat 64 i.val) := by
    have h := congrArg (List.map (fun i : Fin 32 => u.regs.rsp - 88 + BitVec.ofNat 64 i.val)) homes
    simpa [List.map_map] using h
  have random : expectedRandom s r = expectedRandom u q := by
    simp only [expectedRandom, dest, sp]
    congr 1
  by_cases full : r.status = 0
  · have other := success.mp full
    simp [afterExpected, returnExpected, popExpected, nopTrace, nopEvent, spillAddress, rngThunk, rngSlot,
      pc, sp, dest, api, random, full, other]
  · have other : q.status ≠ 0 := fun h => full (success.mpr h)
    have neg : r.status ≠ 0#32 := full
    simp [afterExpected, returnExpected, popExpected, nopTrace, nopEvent, spillAddress, rngThunk, rngSlot,
      pc, sp, dest, api, random, neg, other]
    exact other

theorem completed_clock {g : Grants} {ca ra : Val} {s t : Cpu} (entry : Entry g ca ra s)
    (c : Completion) (r : RandomCompletion) {trace : Transcript} (run : Completed s ca ra c r t trace) :
    ∃ child, Discv5.ShellNow.X86_64.Windows.Finished ca c (childEntry s) child trace.clock := by
  cases run with
  | returned before pc called after endPC =>
    obtain ⟨rfl, _⟩ := before.unique_stop entry (prepare entry r) pc (child_pc s)
    exact ⟨_, called⟩

theorem public_trace {g h : Grants} {ca ra cb rb : Val} {s u t v : Cpu} {c d : Completion}
    {r q : RandomCompletion} {trace other : Transcript}
    (leftEntry : Entry g ca ra s) (rightEntry : Entry h cb rb u)
    (same : PublicEq ca ra cb rb s u c d r q)
    (checked : Equal Discv5.ShellNow.X86_64.Windows.requirements)
    (left : Completed s ca ra c r t trace) (right : Completed u cb rb d q v other) : trace = other := by
  have caller1 := completed_traces leftEntry c r checked left
  have caller2 := completed_traces rightEntry d q checked right
  obtain ⟨child, childDone⟩ := completed_clock leftEntry c r left
  obtain ⟨otherChild, otherDone⟩ := completed_clock rightEntry d q right
  have pubEq : Discv5.ShellNow.X86_64.Windows.PublicEq ca cb (childEntry s) (childEntry u) c d := by
    refine ⟨?_, ?_, ?_, same.clockAPI, same.clock, same.clockHome⟩
    · rw [child_pc, child_pc, same.pc]
    · rw [child_stack leftEntry, child_stack rightEntry]
      simp [spillAddress, same.stack]
    · rw [child_continuation leftEntry, child_continuation rightEntry, same.pc]
  have childTrace := checked.publicTrace g h ca cb c d (childEntry s) (childEntry u) child otherChild trace.clock other.clock
    (child_entry leftEntry) (child_entry rightEntry) pubEq childDone otherDone
  have beforeEq : trace.before = other.before := by
    rw [caller1.1, caller2.1, before_public leftEntry rightEntry same.pc same.stack]
  have afterEq : trace.after = other.after := by
    rw [caller1.2, caller2.2, after_public same.pc same.stack same.destination same.rngAPI same.length same.rngHome same.success]
  cases trace with
  | mk a1 b1 c1 =>
    cases other with
    | mk a2 b2 c2 =>
      change a1 = a2 at beforeEq
      change b1 = b2 at childTrace
      change c1 = c2 at afterEq
      cases beforeEq
      cases childTrace
      cases afterEq
      rfl

theorem peer_concurrency {g : Grants} {ca ra : Val} {s t : Cpu} (entry : Entry g ca ra s)
    (c : Completion) (r : RandomCompletion) (checked : Equal Discv5.ShellNow.X86_64.Windows.requirements)
    {trace : Transcript} (run : Completed s ca ra c r t trace) {a : Val} (peer : Peer s a) (b : BitVec 8) :
    ∃ after, Completed (patch s a b) ca ra c r after trace ∧ after.regs.rax = t.regs.rax ∧
      Saved t after ∧ Ambient t after ∧ Result s after c r ∧
      ∀ p, ¬(frame s.regs.rsp).Contains p → ¬(childFrame s.regs.rsp).Contains p →
        ¬(tick s).Contains p → after.mem.read p = (patch t a b).mem.read p := by
  have patchedEntry := patch_entry entry peer b
  obtain ⟨after, other, done, status, memory⟩ := peer_frame entry c r checked run peer b
  have same : PublicEq ca ra ca ra s (patch s a b) c c r r := by
    refine ⟨rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, Iff.rfl⟩
    exact (patch_continuation entry peer b).symm
  have traces := public_trace entry patchedEntry same checked run done
  subst other
  have oldABI := completed_abi entry c r checked run
  have newABI := completed_abi patchedEntry c r checked done
  have oldResult := (completed_properties entry c r checked run).1
  have newResult := (completed_properties patchedEntry c r checked done).1
  have saved : Saved t after := by
    refine ⟨?_, ?_⟩
    · intro reg allowed
      exact (newABI.2.2.1.1 reg allowed).trans (oldABI.2.2.1.1 reg allowed).symm
    · intro reg allowed
      exact (newABI.2.2.1.2 reg allowed).trans (oldABI.2.2.1.2 reg allowed).symm
  have ambient : Ambient t after := by
    exact ⟨newABI.2.2.2.1.trans oldABI.2.2.2.1.symm,
      newABI.2.2.2.2.1.trans oldABI.2.2.2.2.1.symm,
      newABI.2.2.2.2.2.1.trans oldABI.2.2.2.2.2.1.symm,
      newABI.2.2.2.2.2.2.trans oldABI.2.2.2.2.2.2.symm⟩
  have result : Result s after c r := by
    refine ⟨newResult.1, newResult.2.1, newResult.2.2.1, ?_⟩
    intro i lo hi
    have h := newResult.2.2.2 i lo hi
    change after.mem.read (output s + 8 + BitVec.ofNat 64 i) = (s.mem.write a b).read (output s + 8 + BitVec.ofNat 64 i) at h
    rw [h]
    change (s.mem.write a b).read (output s + 8 + BitVec.ofNat 64 i) = _
    apply Mem.read_write_ne
    intro eq
    apply peer.2.2.2.2.2.2.2.2.1
    rw [← eq]
    have inside := Discv5.ENREndpoint.X86_64.region_offset _ (entry.valid (tick s) (by simp)) (8+i) (by change 8+i < 40; omega)
    simpa [tick, BitVec.ofNat_add, BitVec.add_assoc] using inside
  exact ⟨after, done, status, saved, ambient, result, memory⟩

end Discv5.ShellClock.X86_64.Windows
