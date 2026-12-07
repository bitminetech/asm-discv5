import Proofs.Discv5PrefixEqualX86_64Replay

namespace Discv5.Model.PrefixEqual.X86_64

open X86

def dataMatches (s : Cpu) (full rest : Nat) : Prop :=
  (∀ i, i < full → s.mem.read (s.regs.rdi + BitVec.ofNat 64 i) =
    s.mem.read (s.regs.rsi + BitVec.ofNat 64 i)) ∧
  (rest = 0 ∨ s.mem.read (s.regs.rdi + BitVec.ofNat 64 full) >>> (8 - rest) =
    s.mem.read (s.regs.rsi + BitVec.ofNat 64 full) >>> (8 - rest))

private theorem address_next (base : Val) (i : Nat) :
    base + 1#64 + BitVec.ofNat 64 i = base + BitVec.ofNat 64 (i + 1) := by
  rw [Nat.add_comm i 1, BitVec.ofNat_add, BitVec.add_assoc]

private theorem reads_next (a b stack : Val) (n : Nat) :
    expectedReads a b stack (n + 1) =
      [.inputByte a, .inputByte b] ++ expectedReads (a + 1) (b + 1) stack n := by
  simp [expectedReads, List.range_succ_eq_map, List.flatMap_map, address_next]

private theorem loop_run {base : Val} (full rest : Nat) (restSmall : rest < 8) {s : Cpu}
    (counter : bits s = 8 * full + rest) (start : Cursor base 1 s)
    (canExit : canonical (sitePC base 11) = true)
    (canLoop : canonical (sitePC base 1) = true)
    (canFinish : canonical (sitePC base 20) = true)
    (canReturn : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    let sites := loopSites full (rest != 0)
    ∃ final, Replay base s sites final ∧
      Result s final (clear s ∧ dataMatches s full rest) ∧
      dataReads s sites = expectedReads s.regs.rdi s.regs.rsi s.regs.rsp
        (full + if rest = 0 then 0 else 1) := by
  classical
  induction full generalizing s with
  | zero =>
    have eq : bits s = rest := by simpa using counter
    obtain ⟨final, run, outcome, reads⟩ := end_run start (eq ▸ restSmall) canExit canFinish canReturn
    have condition : (clear s ∧ (bits s = 0 ∨ remainderEqual s)) ↔ (clear s ∧ dataMatches s 0 rest) := by
      simp [dataMatches, remainderEqual, eq]
    refine ⟨final, ?_, ⟨outcome.live, outcome.memory, outcome.stack, outcome.returned, ?_⟩, ?_⟩
    · simpa [← eq] using run
    · rw [← propext condition]
      exact outcome.value
    · simpa [← eq] using reads
  | succ n ih =>
    have fullByte : 8 ≤ bits s := by omega
    let next := executeSites roundSites s
    obtain ⟨head, nextStart, round⟩ := round_run start fullByte canExit canLoop
    have remaining : bits next = 8 * n + rest := by rw [round.count, counter]; omega
    obtain ⟨final, suffix, outcome, reads⟩ := ih remaining nextStart
      (by rwa [round.memory, round.stack])
    have preserved : (clear next ∧ dataMatches next n rest) ↔ (clear s ∧ dataMatches s (n + 1) rest) := by
      unfold dataMatches
      rw [round.clearIff, round.memory, round.left, round.right]
      simp only [address_next]
      constructor
      · rintro ⟨⟨acc, first⟩, tail, remainder⟩
        refine ⟨acc, ?_, remainder⟩
        intro i inside
        cases i with
        | zero => simpa using first
        | succ i => exact tail i (by omega)
      · rintro ⟨acc, fullEqual, remainder⟩
        refine ⟨⟨acc, ?_⟩, ?_, remainder⟩
        · simpa using fullEqual 0 (by omega)
        · exact fun i inside => fullEqual (i + 1) (by omega)
    refine ⟨final, head.trans suffix, ⟨outcome.live, outcome.memory.trans round.memory,
      by rw [outcome.stack, round.stack], by rw [outcome.returned, round.memory, round.stack], ?_⟩, ?_⟩
    · rw [← propext preserved]
      exact outcome.value
    · have size : n + 1 + (if rest = 0 then 0 else 1) = (n + (if rest = 0 then 0 else 1)) + 1 := by omega
      rw [loopSites, reads_append, round.byteReads, reads, round.left, round.right, round.stack,
        size, reads_next]
      rfl

theorem replay (s : Cpu) (loaded : ImageLoaded s.rip s.mem) (running : s.ms = none)
    (canExit : canonical (sitePC s.rip 11) = true)
    (canLoop : canonical (sitePC s.rip 1) = true)
    (canFinish : canonical (sitePC s.rip 20) = true)
    (canReturn : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    ∃ final, Replay s.rip s (callSites (bits s)) final ∧
      Result s final (dataMatches s (bits s / 8) (bits s % 8)) ∧
      dataReads s (callSites (bits s)) =
        expectedReads s.regs.rdi s.regs.rsi s.regs.rsp (Reference.prefixBytes (bits s)) := by
  have start : Cursor s.rip 0 s := ⟨loaded, by simp [sitePC, offsets], running⟩
  obtain ⟨setup, next, initial⟩ := setup_run start
  let s' := retire 0 s
  have registers : s'.regs = {s.regs with r9 := 0} := initial.registers
  have memory : s'.mem = s.mem := initial.memory
  have counter : bits s' = 8 * (bits s / 8) + bits s % 8 := by
    have same : bits s' = bits s := by simp [bits, registers]
    rw [same]
    omega
  obtain ⟨final, run, outcome, reads⟩ := loop_run (bits s / 8) (bits s % 8) (Nat.mod_lt _ (by decide))
    counter next canExit canLoop canFinish (by simpa [memory, registers] using canReturn)
  have matched : (clear s' ∧ dataMatches s' (bits s / 8) (bits s % 8)) ↔
      dataMatches s (bits s / 8) (bits s % 8) := by simp [clear, dataMatches, registers, memory]
  refine ⟨final, setup.trans run, ⟨outcome.live, outcome.memory.trans memory, ?_, ?_, ?_⟩, ?_⟩
  · simpa only [registers] using outcome.stack
  · simpa only [registers, memory] using outcome.returned
  · rw [← propext matched]
    exact outcome.value
  · rw [callSites, reads_append]
    change dataReads (retire 0 s) _ = _
    simpa only [registers, Reference.prefixBytes] using reads

theorem result_eq_reference (s final : Cpu)
    (outcome : Result s final (dataMatches s (bits s / 8) (bits s % 8))) :
    final.regs.rax = Reference.prefixEqual
      (fun i => s.mem.read (s.regs.rdi + BitVec.ofNat 64 i))
      (fun i => s.mem.read (s.regs.rsi + BitVec.ofNat 64 i)) (bits s) := by
  have matchEq : dataMatches s (bits s / 8) (bits s % 8) ↔
      Reference.prefixEqual (fun i => s.mem.read (s.regs.rdi + BitVec.ofNat 64 i))
        (fun i => s.mem.read (s.regs.rsi + BitVec.ofNat 64 i)) (bits s) = 1 := by
    rw [Reference.prefixEqual_eq_one_iff]
    rfl
  rw [outcome.value, propext matchEq]
  unfold Reference.prefixEqual
  split <;> simp

private theorem loop_length (n : Nat) (extra : Bool) :
    (loopSites n extra).length = 10 * n + 8 + if extra then 7 else 0 := by
  induction n with
  | zero => cases extra <;> rfl
  | succ n ih =>
    simp only [loopSites, List.length_append, ih]
    change 10 + _ = _
    omega

theorem call_length (bits : Nat) :
    (callSites bits).length = 10 * (bits / 8) + 9 + if bits % 8 = 0 then 0 else 7 := by
  rw [callSites, List.length_append, loop_length]
  change 1 + _ = _
  by_cases h : bits % 8 = 0 <;> simp [h] <;> omega

private theorem site_offset_unique : ∀ a b : Fin 24, offsets[a.val]! = offsets[b.val]! → a = b := by
  decide +kernel

private theorem site_offset_bound : ∀ a : Fin 24, offsets[a.val]! < 2^64 := by
  decide +kernel

theorem sitePC_injective (base : Val) {a b : Fin 24} (same : sitePC base a = sitePC base b) :
    a = b := by
  have simplify (site : Fin 24) : (sitePC base site - base).toNat = offsets[site.val]! := by
    unfold sitePC
    rw [BitVec.add_comm base, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (site_offset_bound site)]
  have relative := congrArg (fun address => (address - base).toNat) same
  change (sitePC base a - base).toNat = (sitePC base b - base).toNat at relative
  rw [simplify a, simplify b] at relative
  exact site_offset_unique a b relative

theorem Replay.completed_unique {base returnPC : Val} {initial final expected : Cpu}
    {trace reference : List (Fin 24)} (outside : ∀ site, returnPC ≠ sitePC base site)
    (run : Replay base initial trace final) (returned : final.rip = returnPC)
    (other : Replay base initial reference expected) (expectedReturn : expected.rip = returnPC) :
    trace = reference ∧ final = expected := by
  induction run generalizing reference expected with
  | done s =>
    cases other with
    | done => exact ⟨rfl, rfl⟩
    | next site here => exact False.elim (outside site (returned.symm.trans here))
  | @next s final rest site here live fetched tail ih =>
    cases other with
    | done => exact False.elim (outside site (expectedReturn.symm.trans here))
    | next otherSite otherHere _ _ otherTail =>
      have eq := sitePC_injective base (here.symm.trans otherHere)
      subst otherSite
      obtain ⟨suffix, sameFinal⟩ := ih returned otherTail expectedReturn
      exact ⟨congrArg (List.cons site) suffix, sameFinal⟩

end Discv5.Model.PrefixEqual.X86_64
