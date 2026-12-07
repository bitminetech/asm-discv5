import Proofs.Discv5IPFitsARM64Step
import Proofs.Discv5IPFitsARM64Authority

namespace Discv5.IPFits.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt write_same write_other)
open Discv5.Bucket.ARM64 (pushed setupTrace)

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

def event (base : Address) (i : Site) : Access := ⟨sitePC base i, none, none⟩

structure Arguments (initial current : State) : Prop where
  candidate : current.readReg64 (.gpr 19) = candidateBase initial
  bucket : current.readReg64 (.gpr 20) = initial.readReg64 .x2
  excluded : current.readReg64 (.gpr 21) = initial.readReg64 .x3
  base : current.readReg64 (.gpr 27) = stateBase initial

private theorem saved_granted {s : State} (entry : Entry s) (n : Nat) (fit : n ≤ 5) :
    TraceGranted s (Discv5.Bucket.ARM64.saveTrace s n) := by
  induction n with
  | zero =>
    intro observation seen
    simp [Discv5.Bucket.ARM64.saveTrace] at seen
  | succ n ih =>
    have site : n + 2 < 73 := by omega
    apply (ih (by omega)).append
    exact TraceGranted.one (caller_write_granted entry ⟨n + 2, site⟩
      (grant_stack_write (off := 16 * (n + 1)) (width := 16) entry (by omega)))

theorem setup_granted {s : State} (entry : Entry s) : TraceGranted s (setupTrace s) := by
  have first := caller_write_granted entry (0 : Site) (grant_stack_write (off := 0) (width := 16) entry (by decide))
  have firstGrant : Granted s ⟨s.pc, none, some ((stack s).base, 16)⟩ := by
    simpa only [sitePC, show (BitVec.ofNat 64 (4 * (0 : Site).val)) = 0#64 from rfl,
      show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using first
  exact (TraceGranted.one firstGrant |>.append (TraceGranted.one (plain_granted entry 1))).append (saved_granted entry 5 (by decide))

def prepareTrace (s : State) : List Access :=
  setupTrace s ++ [event s.pc 7, event s.pc 8, event s.pc 9, event s.pc 10,
    ⟨sitePC s.pc 11, some (context s, 8), none⟩]

def limitsTrace (s : State) : List Access :=
  [⟨sitePC s.pc 12, some (stateBase s + 0x808#64, 8), none⟩,
    ⟨sitePC s.pc 13, some (stateBase s + 0x810#64, 8), none⟩, event s.pc 14, event s.pc 15]

theorem prepare_arguments {s : State} (entry : Entry s) :
    ∃ t trace, Replay s.pc (returnPC s) s trace t ∧ Cursor s 12 t ∧ Arguments s t ∧ trace.length = 12 ∧ TraceGranted s trace ∧ trace = prepareTrace s := by
  let first := pushed s 6
  have firstCursor : Cursor s 7 first := by
    have stackBase : (Discv5.Bucket.ARM64.stack s).base = (stack s).base := rfl
    have memory : first.mem = s.mem.writeBytes (Discv5.Bucket.ARM64.stack s).base
        (Discv5.Bucket.ARM64.savedBytes s 6) := rfl
    have sp : first.sp = (Discv5.Bucket.ARM64.stack s).base := rfl
    have pc : first.pc = sitePC s.pc 7 := rfl
    rw [stackBase] at memory sp
    have running : first.status = .Running := by
      change s.status = .Running
      exact entry.running
    have stored : first.mem = spilled s := by
      unfold spilled
      exact memory
    refine ⟨pc, running, stored, sp, ?_⟩
    refine ⟨?_, ?_⟩
    · unfold first pushed ambient
      rfl
    · intro r keep
      have avoid (h : r = 29#5) : False := by
        subst r
        contradiction
      by_cases zr : r = 31#5
      · subst r
        rfl
      · have neqZero : (r == 31#5) = false := beq_eq_false_iff_ne.mpr zr
        simp only [first, pushed, State.readReg64, State.setPC, State.setMem, State.writeReg64,
          RegFile.read, RegFile.write, neqZero, Bool.false_eq_true, if_false]
        simp
        intro bad
        exact (avoid bad).elim
  obtain ⟨move7, c8⟩ := firstCursor.moveAt (j := 8) entry 28 0 (by decide) (by decide) rfl rfl
  obtain ⟨move8, c9⟩ := c8.moveAt (j := 9) entry 19 1 (by decide) (by decide) rfl rfl
  obtain ⟨move9, c10⟩ := c9.moveAt (j := 10) entry 20 2 (by decide) (by decide) rfl rfl
  obtain ⟨move10, c11⟩ := c10.moveAt (j := 11) entry 21 3 (by decide) (by decide) rfl rfl
  let t8 := writeAt first 28 (first.readReg64 .x0) (sitePC s.pc 8)
  let t9 := writeAt t8 19 (first.readReg64 .x1) (sitePC s.pc 9)
  let t10 := writeAt t9 20 (first.readReg64 .x2) (sitePC s.pc 10)
  let t11 := writeAt t10 21 (first.readReg64 .x3) (sitePC s.pc 11)
  have at11 : Cursor s 11 t11 := c11
  have readable : t11.mem.canRead (context s) 8 = true := by
    rw [at11.mem]
    exact (context_spill entry).1
  obtain ⟨load, c12⟩ := at11.loadWordAt (j := 12) entry 27 28 8 (context s) (by decide) (by decide) rfl readable rfl rfl
  let t12 := writeAt t11 27 (t11.mem.read64 (context s)) (sitePC s.pc 12)
  have at12 : Cursor s 12 t12 := c12
  have baseValue : t12.readReg64 (.gpr 27) = stateBase s := by
    unfold t12
    rw [write_same _ _ _ _ (by decide), at11.mem]
    exact (context_spill entry).2
  refine ⟨t12, _, (setup entry).append (move7.append (move8.append (move9.append
    (move10.append load)))), at12, ⟨rfl, rfl, rfl, baseValue⟩, rfl, ?_, rfl⟩
  exact (setup_granted entry).append ((TraceGranted.one (plain_granted entry 7)).append
    ((TraceGranted.one (plain_granted entry 8)).append ((TraceGranted.one (plain_granted entry 9)).append
      ((TraceGranted.one (plain_granted entry 10)).append
        (TraceGranted.one (caller_read_granted entry 11 (grant_context entry)))))))

theorem Arguments.write_scratch {initial s : State} (args : Arguments initial s)
    (r : BitVec 5) (v pc : Address) (tiny : r.toNat < 19) :
    Arguments initial (writeAt s r v pc) := by
  have other (q : BitVec 5) (big : 19 ≤ q.toNat) :
      (writeAt s r v pc).readReg64 (.gpr q) = s.readReg64 (.gpr q) :=
    write_other s r q v pc (fun eq => by rw [eq] at big; omega)
  exact ⟨(other 19 (by decide)).trans args.candidate, (other 20 (by decide)).trans args.bucket,
    (other 21 (by decide)).trans args.excluded, (other 27 (by decide)).trans args.base⟩

def limitsDisabled (s : State) : Bool := (policy s).bucketLimit == 0 && (policy s).tableLimit == 0

theorem limits_guard {initial s : State} (entry : Entry initial) (cursor : Cursor initial 12 s)
    (args : Arguments initial s) :
    ∃ t trace, Replay initial.pc (returnPC initial) s trace t ∧
      Cursor initial (if limitsDisabled initial then 65 else 16) t ∧ Arguments initial t ∧
      trace.length = 4 ∧ TraceGranted initial trace ∧ trace = limitsTrace initial := by
  let b := stateBase initial + 0x808#64
  let a := stateBase initial + 0x810#64
  have addressB : s.readReg64 (.gpr 27) + 0x808#64 = b := by rw [args.base]
  have grantB : s.mem.canRead b 8 = true := by
    rw [cursor.mem]
    simpa only [b, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      (policy_word entry 0 (by decide)).1
  obtain ⟨readB, c13⟩ := cursor.loadWordAt (j := 13) entry 9 27 0x808 b (by decide)
    (by decide) addressB grantB rfl rfl
  let t13 := writeAt s 9 (s.mem.read64 b) (sitePC initial.pc 13)
  have at13 : Cursor initial 13 t13 := c13
  have args13 : Arguments initial t13 := args.write_scratch 9 _ _ (by decide)
  have addressA : t13.readReg64 (.gpr 27) + 0x810#64 = a := by rw [args13.base]
  have grantA : t13.mem.canRead a 8 = true := by
    rw [at13.mem]
    have move : stateBase initial + 0x808#64 + BitVec.ofNat 64 8 = a := by
      rw [BitVec.add_assoc]
      rfl
    rw [← move]
    exact (policy_word entry 8 (by decide)).1
  obtain ⟨readA, c14⟩ := at13.loadWordAt (j := 14) entry 10 27 0x810 a (by decide)
    (by decide) addressA grantA rfl rfl
  let t14 := writeAt t13 10 (t13.mem.read64 a) (sitePC initial.pc 14)
  have at14 : Cursor initial 14 t14 := c14
  obtain ⟨merge, c15⟩ := at14.orAt (j := 15) entry 9 (.gpr 9) (.gpr 10) (by decide) rfl rfl
  let t15 := writeAt t14 9 (t14.readReg64 (.gpr 9) ||| t14.readReg64 (.gpr 10)) (sitePC initial.pc 15)
  have at15 : Cursor initial 15 t15 := c15
  have args14 : Arguments initial t14 := args13.write_scratch 10 _ _ (by decide)
  have args15 : Arguments initial t15 := args14.write_scratch 9 _ _ (by decide)
  have regB : t14.readReg64 (.gpr 9) = (policy initial).bucketLimit := by
    unfold t14 t13
    rw [write_other _ _ _ _ _ (by decide), write_same _ _ _ _ (by decide), cursor.mem]
    simpa only [policy, b, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      (policy_word entry 0 (by decide)).2
  have regA : t14.readReg64 (.gpr 10) = (policy initial).tableLimit := by
    unfold t14
    rw [write_same _ _ _ _ (by decide), at13.mem]
    have move : stateBase initial + 0x808#64 + BitVec.ofNat 64 8 = a := by
      rw [BitVec.add_assoc]
      rfl
    have word := (policy_word entry 8 (by decide)).2
    change (spilled initial).read64 (stateBase initial + 0x808#64 + BitVec.ofNat 64 8) =
      initial.mem.read64 (stateBase initial + 0x808#64 + BitVec.ofNat 64 8) at word
    rw [move] at word
    change (spilled initial).read64 a = initial.mem.read64 a
    exact word
  have zero : (t15.readReg .W64 (.gpr 9) == 0#64) = limitsDisabled initial := by
    change (t15.readReg64 (.gpr 9) == 0#64) = _
    unfold t15
    rw [write_same _ _ _ _ (by decide), regA, regB]
    unfold limitsDisabled
    apply Bool.eq_iff_iff.mpr
    simp [BitVec.or_eq_zero_iff]
  have dest : BitVec.ofNat 64 (4 * (15 : Site).val) +
      (if limitsDisabled initial then 200#64 else 4#64) =
      BitVec.ofNat 64 (4 * (if limitsDisabled initial then (65 : Site) else 16).val) := by
    cases limitsDisabled initial <;> rfl
  obtain ⟨branch, final⟩ := at15.cbzAt entry .W64 9 200 (limitsDisabled initial) rfl zero dest
  refine ⟨_, _, readB.append (readA.append (merge.append branch)), final,
    ⟨args15.candidate, args15.bucket, args15.excluded, args15.base⟩, rfl, ?_, rfl⟩
  have gb : ReadGrant initial b 8 := by
    simpa [b, policyLoan] using grant_policy (off := 0) (width := 8) entry (by decide)
  have ga : ReadGrant initial a 8 := by
    have eq : (policyLoan initial).base + BitVec.ofNat 64 8 = a := by
      change stateBase initial + 0x808#64 + 8#64 = a
      rw [BitVec.add_assoc]
      rfl
    exact eq ▸ grant_policy (off := 8) (width := 8) entry (by decide)
  exact (TraceGranted.one (caller_read_granted entry 12 gb)).append
    ((TraceGranted.one (caller_read_granted entry 13 ga)).append
      ((TraceGranted.one (plain_granted entry 14)).append (TraceGranted.one (plain_granted entry 15))))

end Discv5.IPFits.ARM64
