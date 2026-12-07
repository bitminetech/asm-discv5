import Proofs.Discv5PrefixEqualARM64Replay
import Requirements.Discv5PrefixEqualARM64

namespace Discv5.Model.PrefixEqual.ARM64

open Arm64
open Discv5.Model.ByteEqual.ARM64 (readable)

def guardTrace (base : BitVec 64) : List Observation :=
  [(base + 4, none), (base + 8, none)]

def endTrace (base left right : BitVec 64) (extra : Bool) : List Observation :=
  guardTrace base ++ [(base + 36, none)] ++
    (if extra then remainderTrace base left right else []) ++
    [(base + 68, none), (base + 72, none), (base + 76, none)]

def loopTrace (base : BitVec 64) : Nat → BitVec 64 → BitVec 64 → Bool → List Observation
  | 0, left, right, extra => endTrace base left right extra
  | n + 1, left, right, extra => guardTrace base ++ bodyTrace base left right ++
    loopTrace base n (left + 1) (right + 1) extra

def callTrace (base left right : BitVec 64) (bits : Nat) : List Observation :=
  (base, none) :: loopTrace base (bits / 8) left right (bits % 8 != 0)

private theorem preserve_pc (s : State) (pc : BitVec 64) :
    Preserves s (s.setPC pc) := ⟨rfl, fun _ _ _ _ _ _ _ _ => rfl⟩

private theorem preserve_checked (s : State) : Preserves s (checked s) :=
  ⟨rfl, fun _ _ _ _ _ _ _ _ => rfl⟩

theorem zero_bits_iff (s : State) : s.readReg64 (.gpr 2) = 0#64 ↔ bits s = 0 := by
  change s.regs.read 2#5 = 0#64 ↔ (s.regs.read 2#5).toNat = 0
  exact BitVec.toNat_eq

structure Result (s final : State) (condition : Prop) : Prop where
  preserved : Preserves s final
  pc : final.pc = s.regs.read 30#5
  value : letI := Classical.propDecidable; final.regs.read 0#5 = if condition then 1 else 0

private theorem finish_result (s : State) : Result s (execute finish s) (clear s) := by
  classical
  obtain ⟨result, returnPC, _⟩ := finish_effect s
  refine ⟨finish_frame s, returnPC, ?_⟩
  by_cases h : clear s <;> simpa [clear, h] using result

theorem end_run {base : BitVec 64} {s : State} (image : ImageLoaded base s.mem)
    (running : s.status = .Running) (here : s.pc = base + 4#64)
    (small : bits s < 8)
    (readA : readable s.mem (s.regs.read 0#5) (if bits s = 0 then 0 else 1))
    (readB : readable s.mem (s.regs.read 1#5) (if bits s = 0 then 0 else 1)) :
    ∃ final, Replay base s (endTrace base (s.regs.read 0#5) (s.regs.read 1#5) (bits s != 0)) final ∧
      Result s final (clear s ∧ remainderEqual s) := by
  classical
  let step₁ := execute guard s
  let step₂ := execute [remainderGuard] step₁
  have eq₁ : step₁ = (checked s).setPC (s.pc + 32#64) := guard_less s small
  have pc₁ : step₁.pc = base + 36#64 := by rw [eq₁, show s.pc = _ from here]; simp [State.setPC, BitVec.add_assoc]
  have frame₁ : Preserves s step₁ :=
    eq₁ ▸ (preserve_checked s).trans (preserve_pc (checked s) (s.pc + 32#64))
  have guard := guard_run image running here
  have tailGuard := remainder_guard_run (s := step₁)
    (frame₁.memory.symm ▸ image) (frame₁.running.trans running) pc₁
  have argLeft : step₁.regs.read 0#5 = s.regs.read 0#5 := by rw [eq₁]; rfl
  have argRight : step₁.regs.read 1#5 = s.regs.read 1#5 := by rw [eq₁]; rfl
  have argBits : bits step₁ = bits s := by rw [eq₁]; rfl
  have clear₁ : clear step₁ ↔ clear s := by rw [eq₁]; rfl
  by_cases empty : bits s = 0
  · have zero : step₁.readReg64 (.gpr 2) = 0 := (zero_bits_iff _).mpr (argBits.trans empty)
    have eq₂ : step₂ = step₁.setPC (step₁.pc + 32#64) := by
      rw [show step₂ = execute [remainderGuard] step₁ from rfl, remainder_guard_effect, if_pos zero]
      rfl
    have frame₂ : Preserves s step₂ := frame₁.trans (eq₂ ▸ preserve_pc step₁ _)
    have pc₂ : step₂.pc = base + 68#64 := by rw [eq₂, pc₁]; simp [State.setPC, BitVec.add_assoc]
    let final := execute finish step₂
    have finishTrace := finish_run (s := step₂)
      (frame₂.memory.symm ▸ image) (frame₂.running.trans running) pc₂
    have outcome := finish_result step₂
    have clear₂ : clear step₂ ↔ clear s := by rw [eq₂]; exact clear₁
    refine ⟨final, ?_, ⟨frame₂.trans outcome.preserved, outcome.pc.trans frame₂.link, ?_⟩⟩
    · simpa [endTrace, guardTrace, empty] using (guard.trans (tailGuard.trans finishTrace))
    · simpa [clear₂, remainderEqual, empty] using outcome.value
  · have nonzero : step₁.readReg64 (.gpr 2) ≠ 0 := by
      intro zero
      exact empty (argBits.symm.trans ((zero_bits_iff _).mp zero))
    have eq₂ : step₂ = step₁.advancePC := by
      rw [show step₂ = execute [remainderGuard] step₁ from rfl, remainder_guard_effect, if_neg nonzero]
    have frame₂ : Preserves s step₂ := frame₁.trans (eq₂ ▸ preserve_pc step₁ _)
    have pc₂ : step₂.pc = base + 40#64 := by rw [eq₂, show step₁.advancePC.pc = step₁.pc + 4#64 from rfl, pc₁, BitVec.add_assoc]; rfl
    have left₂ : step₂.regs.read 0#5 = s.regs.read 0#5 := by rw [eq₂]; exact argLeft
    have right₂ : step₂.regs.read 1#5 = s.regs.read 1#5 := by rw [eq₂]; exact argRight
    have bits₂ : bits step₂ = bits s := by rw [eq₂]; exact argBits
    have clear₂ : clear step₂ ↔ clear s := by rw [eq₂]; exact clear₁
    have readLeft : step₂.mem.canRead (step₂.regs.read 0#5) 1 = true := by
      rw [frame₂.memory, left₂]
      simpa using readA 0 (by simp [empty])
    have readRight : step₂.mem.canRead (step₂.regs.read 1#5) 1 = true := by
      rw [frame₂.memory, right₂]
      simpa using readB 0 (by simp [empty])
    let step₃ := execute remainderBody step₂
    have tailRun := remainder_run (s := step₂) (frame₂.memory.symm ▸ image)
      (frame₂.running.trans running) pc₂ readLeft readRight
    obtain ⟨tailFrame, tailPC, tailClear⟩ := remainder_update step₂ (bits₂ ▸ small) readLeft readRight
    have frame₃ := frame₂.trans tailFrame
    have pc₃ : step₃.pc = base + 68#64 := by
      change step₃.pc = step₂.pc + 28#64 at tailPC
      rw [tailPC, pc₂, BitVec.add_assoc]
      rfl
    have finishTrace := finish_run (s := step₃)
      (frame₃.memory.symm ▸ image) (frame₃.running.trans running) pc₃
    have outcome := finish_result step₃
    have clear₃ : clear step₃ ↔ clear s ∧ remainderEqual s := by
      change clear step₃ ↔ _ at tailClear
      rw [tailClear, clear₂, frame₂.memory, left₂, right₂, bits₂, remainderEqual, or_iff_right empty]
    refine ⟨_, ?_, ⟨frame₃.trans outcome.preserved, outcome.pc.trans frame₃.link, ?_⟩⟩
    · simpa [endTrace, guardTrace, empty, left₂, right₂, List.append_assoc] using
        (guard.trans (tailGuard.trans (tailRun.trans finishTrace)))
    · rw [← propext clear₃]
      exact outcome.value

def dataMatches (s : State) (full rest : Nat) : Prop :=
  (∀ i, i < full →
    s.mem.read8 (s.regs.read 0#5 + BitVec.ofNat 64 i) =
      s.mem.read8 (s.regs.read 1#5 + BitVec.ofNat 64 i)) ∧
  (rest = 0 ∨
    s.mem.read8 (s.regs.read 0#5 + BitVec.ofNat 64 full) >>> (8 - rest) =
      s.mem.read8 (s.regs.read 1#5 + BitVec.ofNat 64 full) >>> (8 - rest))

private theorem address_next (base : BitVec 64) (i : Nat) :
    base + 1#64 + BitVec.ofNat 64 i = base + BitVec.ofNat 64 (i + 1) := by
  rw [Nat.add_comm i 1, BitVec.ofNat_add, BitVec.add_assoc]

private theorem read_tail {memory : Memory} {base : BitVec 64} {n : Nat}
    (read : readable memory base (n + 1)) : readable memory (base + 1#64) n := by
  intro i within
  rw [address_next]
  exact read _ (by omega)

theorem loop_run {base : BitVec 64} (full rest : Nat) (restSmall : rest < 8)
    {s : State} (counter : bits s = 8 * full + rest)
    (image : ImageLoaded base s.mem) (running : s.status = .Running)
    (here : s.pc = base + 4#64)
    (readA : readable s.mem (s.regs.read 0#5) (full + if rest = 0 then 0 else 1))
    (readB : readable s.mem (s.regs.read 1#5) (full + if rest = 0 then 0 else 1)) :
    ∃ final, Replay base s (loopTrace base full (s.regs.read 0#5) (s.regs.read 1#5) (rest != 0)) final ∧
      Result s final (clear s ∧ dataMatches s full rest) := by
  classical
  induction full generalizing s with
  | zero =>
    have eq : bits s = rest := by simpa using counter
    obtain ⟨final, run, outcome⟩ := end_run image running here
      (eq ▸ restSmall) (by simpa [eq] using readA) (by simpa [eq] using readB)
    refine ⟨final, ?_, ⟨outcome.preserved, outcome.pc, ?_⟩⟩
    · simpa [loopTrace, eq] using run
    · simpa [remainderEqual, eq, dataMatches] using outcome.value
  | succ n ih =>
    have fullByte : 8 ≤ bits s := by omega
    have enough : ¬ (s.readReg64 (.gpr 2)).ult 8#64 = true := by
      change ¬ (s.regs.read 2#5).ult 8#64 = true
      simpa [BitVec.ult, bits] using fullByte
    let middle := execute guard s
    let next := execute body middle
    have eqMid : middle = (checked s).advancePC := by
      rw [show middle = execute guard s from rfl, guard_effect, if_neg enough]
    have pcMid : middle.pc = base + 12#64 := by
      rw [eqMid]
      change s.pc + 4#64 + 4#64 = _
      rw [here, BitVec.add_assoc, BitVec.add_assoc]
      rfl
    have midMemory : middle.mem = s.mem := by rw [eqMid]; rfl
    have midRunning : middle.status = .Running := by rw [eqMid]; exact running
    have midLeft : middle.regs.read 0#5 = s.regs.read 0#5 := by rw [eqMid]; rfl
    have midRight : middle.regs.read 1#5 = s.regs.read 1#5 := by rw [eqMid]; rfl
    have leftHead : s.mem.canRead (s.regs.read 0#5) 1 = true :=
      by simpa using readA 0 (by omega)
    have rightHead : s.mem.canRead (s.regs.read 1#5) 1 = true :=
      by simpa using readB 0 (by omega)
    have guardRun := guard_run image running here
    have bodyRun := body_run (s := middle) (midMemory.symm ▸ image) midRunning pcMid
      (by rwa [midMemory, midLeft]) (by rwa [midMemory, midRight])
    have round : Iteration s next := round_effect s fullByte leftHead rightHead
    have remaining : bits next = 8 * n + rest := by rw [round.bits, counter]; omega
    have readA' : readable next.mem (next.regs.read 0#5) (n + if rest = 0 then 0 else 1) := by
      rw [round.frameEq.memory, round.left]
      apply read_tail
      simpa [Nat.add_assoc, Nat.add_comm 1] using readA
    have readB' : readable next.mem (next.regs.read 1#5) (n + if rest = 0 then 0 else 1) := by
      rw [round.frameEq.memory, round.right]
      apply read_tail
      simpa [Nat.add_assoc, Nat.add_comm 1] using readB
    obtain ⟨final, suffix, outcome⟩ := ih remaining (round.frameEq.memory.symm ▸ image)
      (round.frameEq.running.trans running) (round.pc.trans here) readA' readB'
    have matchEq : (clear next ∧ dataMatches next n rest) ↔ (clear s ∧ dataMatches s (n + 1) rest) := by
      unfold dataMatches
      rw [round.clearIff, round.frameEq.memory, round.left, round.right]
      simp only [address_next]
      constructor
      · rintro ⟨⟨acc, head⟩, tail, remainder⟩
        refine ⟨acc, ?_, remainder⟩
        intro i inside
        cases i with
        | zero => simpa using head
        | succ i => exact tail i (by omega)
      · rintro ⟨acc, fullEqual, remainder⟩
        refine ⟨⟨acc, ?_⟩, ?_, remainder⟩
        · simpa using fullEqual 0 (by omega)
        · exact fun i inside => fullEqual (i + 1) (by omega)
    refine ⟨final, ?_, ⟨round.frameEq.trans outcome.preserved,
      outcome.pc.trans round.frameEq.link, ?_⟩⟩
    · rw [midLeft, midRight] at bodyRun
      rw [round.left, round.right] at suffix
      simpa [loopTrace, guardTrace, List.append_assoc] using guardRun.trans (bodyRun.trans suffix)
    · rw [← propext matchEq]
      exact outcome.value

private theorem setup_preserves (s : State) :
    Preserves s (execute [setup] s) := by
  rw [setup_effect]
  refine ⟨rfl, ?_⟩
  intro i _ _ _ _ _ _ h₆
  simp [State.writeReg64, State.advancePC, RegFile.read, RegFile.write, h₆]

theorem replay (s : State) (loaded : ImageLoaded s.pc s.mem) (running : s.status = .Running)
    (readA : readable s.mem (s.regs.read 0#5) (Reference.prefixBytes (bits s)))
    (readB : readable s.mem (s.regs.read 1#5) (Reference.prefixBytes (bits s))) :
    ∃ final, Replay s.pc s (callTrace s.pc (s.regs.read 0#5) (s.regs.read 1#5) (bits s)) final ∧
      Preserves s final ∧ final.pc = s.regs.read 30#5 ∧
      final.regs.read 0#5 = Reference.prefixEqual
        (fun i => s.mem.read8 (s.regs.read 0#5 + BitVec.ofNat 64 i))
        (fun i => s.mem.read8 (s.regs.read 1#5 + BitVec.ofNat 64 i)) (bits s) := by
  let started := execute [setup] s
  have frame := setup_preserves s
  have here : started.pc = s.pc + 4#64 := by change (execute [setup] s).pc = _; rw [setup_effect]; rfl
  have addrA : started.regs.read 0#5 = s.regs.read 0#5 := by change (execute [setup] s).regs.read 0#5 = _; rw [setup_effect]; rfl
  have addrB : started.regs.read 1#5 = s.regs.read 1#5 := by change (execute [setup] s).regs.read 1#5 = _; rw [setup_effect]; rfl
  have count : bits started = bits s := by change bits (execute [setup] s) = _; rw [setup_effect]; rfl
  have counter : bits started = 8 * (bits s / 8) + bits s % 8 := by rw [count]; omega
  have clearSetup : clear started := by change clear (execute [setup] s); rw [setup_effect]; rfl
  obtain ⟨final, tail, outcome⟩ := loop_run (bits s / 8) (bits s % 8)
    (Nat.mod_lt _ (by decide)) counter (frame.memory.symm ▸ loaded) (frame.running.trans running)
    here (by rwa [frame.memory, addrA]) (by rwa [frame.memory, addrB])
  have initial := setup_run loaded running rfl
  rw [addrA, addrB] at tail
  refine ⟨final, initial.trans tail, frame.trans outcome.preserved, outcome.pc.trans frame.link, ?_⟩
  have matchEq : dataMatches started (bits s / 8) (bits s % 8) ↔
      Reference.prefixEqual
        (fun i => s.mem.read8 (s.regs.read 0#5 + BitVec.ofNat 64 i))
        (fun i => s.mem.read8 (s.regs.read 1#5 + BitVec.ofNat 64 i)) (bits s) = 1 := by
    rw [Reference.prefixEqual_eq_one_iff, dataMatches, frame.memory, addrA, addrB]
  classical
  rw [outcome.value, propext ((and_iff_right clearSetup).trans matchEq)]
  unfold Reference.prefixEqual
  split <;> simp

theorem loopTrace_length (base left right : BitVec 64) (full : Nat) (extra : Bool) :
    (loopTrace base full left right extra).length = 8 * full + 6 + if extra then 7 else 0 := by
  induction full generalizing left right with
  | zero =>
    cases extra <;> rfl
  | succ n ih =>
    simp only [loopTrace, List.length_append, ih]
    change 2 + 6 + (8 * n + 6 + (if extra then 7 else 0)) = _
    omega

theorem callTrace_length (base left right : BitVec 64) (bits : Nat) :
    (callTrace base left right bits).length = 8 * (bits / 8) + 7 + if bits % 8 = 0 then 0 else 7 := by
  rw [callTrace, List.length_cons, loopTrace_length]
  by_cases h : bits % 8 = 0 <;> simp [h] <;> omega

theorem loopTrace_reads (base left right : BitVec 64) (full : Nat) (extra : Bool) :
    (loopTrace base full left right extra).filterMap Prod.snd =
      (List.range (full + if extra then 1 else 0)).flatMap
        (fun i => [left + BitVec.ofNat 64 i, right + BitVec.ofNat 64 i]) := by
  induction full generalizing left right with
  | zero => cases extra <;> simp [loopTrace, guardTrace, endTrace, remainderTrace]
  | succ n ih =>
    have counts : n + 1 + (if extra then 1 else 0) = (n + (if extra then 1 else 0)) + 1 := by omega
    rw [loopTrace, List.filterMap_append, ih, counts, List.range_succ_eq_map]
    simp [guardTrace, bodyTrace, List.flatMap_map, address_next]

theorem callTrace_reads (base left right : BitVec 64) (bits : Nat) :
    (callTrace base left right bits).filterMap Prod.snd =
      (List.range (Reference.prefixBytes bits)).flatMap
        (fun i => [left + BitVec.ofNat 64 i, right + BitVec.ofNat 64 i]) := by
  rw [callTrace, List.filterMap_cons_none (by rfl), loopTrace_reads]
  by_cases h : bits % 8 = 0 <;> simp [Reference.prefixBytes, h]

/-- At a valid return address outside the leaf, every completed fetched replay has
the same observations and final state. -/
theorem Replay.completed_unique {base returnPC : BitVec 64}
    {initial final other : State} {trace otherTrace : List Observation}
    (outside : ∀ site : Fin 20, returnPC ≠ base + BitVec.ofNat 64 (4 * site.val))
    (first : Replay base initial trace final) (firstReturns : final.pc = returnPC)
    (second : Replay base initial otherTrace other) (secondReturns : other.pc = returnPC) :
    trace = otherTrace ∧ final = other := by
  induction first generalizing otherTrace other with
  | done s =>
    cases second with
    | done => exact ⟨rfl, rfl⟩
    | next site here => exact False.elim (outside site (firstReturns.symm.trans here))
  | @next initial final trace site here running fetched tail ih =>
    cases second with
    | done => exact False.elim (outside site (secondReturns.symm.trans here))
    | next otherSite _ _ otherFetch otherTail =>
      have instructionEq := Option.some.inj (fetched.symm.trans otherFetch)
      have sameStart :
          (program base).evalInst instructions[site.val]! initial =
            (program base).evalInst instructions[otherSite.val]! initial :=
        congrArg (fun instruction => (program base).evalInst instruction initial) instructionEq
      obtain ⟨sameTrace, sameFinish⟩ := ih firstReturns (sameStart.symm ▸ otherTail) secondReturns
      exact ⟨by rw [instructionEq, sameTrace], sameFinish⟩

end Discv5.Model.PrefixEqual.ARM64
