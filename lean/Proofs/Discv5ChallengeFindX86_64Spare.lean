import Proofs.Discv5ChallengeFindX86_64Advance

namespace Discv5.ChallengeFind.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress)

set_option maxRecDepth 6000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

structure SpareOK (initial s : Cpu) (index : Nat) (spare : Spare) : Prop where
  reg : s.regs.r14 = spareAddress initial spare
  before : ∀ pair, spare = some pair → pair.1 < index
  sent : ∀ pair, spare = some pair → s.mem.readSize .q (sentAddress initial pair.1) = pair.2

theorem SpareOK.transport {initial s t : Cpu} {index : Nat} {spare : Spare}
    (valid : SpareOK initial s index spare) (reg : t.regs.r14 = s.regs.r14)
    (sent : ∀ j < index, t.mem.readSize .q (sentAddress initial j) = s.mem.readSize .q (sentAddress initial j)) :
    SpareOK initial t index spare :=
  ⟨reg.trans valid.reg, valid.before, fun pair eq => (sent _ (valid.before pair eq)).trans (valid.sent pair eq)⟩

theorem SpareOK.afterExpiry {a : Authority} {initial s t : Cpu} {index : Nat} {spare : Spare}
    (entry : Entry a initial) (listed : index < slotCount) (valid : SpareOK initial s index spare)
    (reg : t.regs.r14 = s.regs.r14) (mem : t.mem = sentAfter initial s.mem index) :
    SpareOK initial t index spare := by
  apply valid.transport reg
  intro j hj
  rw [mem, sentAfter]
  split
  · rw [clear_read_sent entry listed (by omega), if_neg (by omega : j ≠ index)]
  · rfl

theorem SpareOK.step {initial s : Cpu} {index : Nat} {spare : Spare}
    (valid : SpareOK initial s index spare) : SpareOK initial s (index + 1) spare :=
  ⟨valid.reg, fun _ eq => Nat.lt_succ_of_lt (valid.before _ eq), valid.sent⟩

private theorem slot_nonzero {a : Authority} {s : Cpu} (entry : Entry a s) {i : Nat} (listed : i < slotCount) :
    slotAddress (table s) i ≠ 0#64 := by
  intro eq
  have h := table_offset_nat entry listed (off := 0) (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, eq] at h
  have zero : (table s).toNat = 0 := by change 0 = _ at h; omega
  exact entry.tableNonzero (BitVec.eq_of_toNat_eq zero)

def freeTrace (s : Cpu) (spare : Spare) : List Access :=
  [event s.rip 49, event s.rip 50] ++ match spare with
    | none => [event s.rip 53]
    | some (j, previous) => [sentEvent s 51 j, event s.rip 52] ++
        if previous = 0#64 then [] else [event s.rip 53]

def rankingTrace (s : Cpu) (i : Nat) (old : Address) : List Access :=
  [sentEvent s 45 i, event s.rip 46] ++
    if (slotData s i).sent < old then [event s.rip 47, event s.rip 48] else []

def occupiedTrace (s : Cpu) (i : Nat) (spare : Spare) : List Access :=
  [event s.rip 40, event s.rip 41] ++ match spare with
    | none => [event s.rip 47, event s.rip 48]
    | some (j, previous) => [sentEvent s 42 j, event s.rip 43, event s.rip 44] ++
        if previous = 0#64 then [] else rankingTrace s i previous

private theorem checkSpare {a : Authority} {initial s : Cpu} (entry : Entry a initial)
    {i n : Nat} (spare : Spare) (usage : Bool) (listed : i < slotCount)
    (ready : LoopState initial s (if usage then 40 else 49) i n) (owns : SpareOK initial s i spare) :
    ∃ t, Replay initial.rip (continuation initial) s
      (if usage then [event initial.rip 40, event initial.rip 41] else [event initial.rip 49, event initial.rip 50]) t ∧
      LoopState initial t (if usage then if spare.isNone then 47 else 42 else if spare.isNone then 53 else 51) i n ∧
      t.mem = s.mem ∧ t.regs.r14 = s.regs.r14 := by
  have flag : (s.regs.r14 == 0#64) = spare.isNone := by
    rw [owns.reg]
    cases spare with
    | none => rfl
    | some pair =>
      have rank := owns.before pair rfl
      exact beq_eq_false_iff_ne.mpr (slot_nonzero entry (by omega))
  cases usage
  · obtain ⟨test, c50, zf⟩ := ready.cursor.testRegisterAt (j := 50) entry .r14 rfl rfl
    have condition : Cc.e.eval (testRegister s .r14 (sitePC initial.rip 50)).flags = spare.isNone := zf.trans flag
    cases spare
    · obtain ⟨jump, c53⟩ := c50.branchAt (j := 53) entry .e 7 true rfl condition rfl
      exact ⟨_, test.append jump, ready.same c53 rfl rfl rfl rfl rfl rfl rfl, rfl, rfl⟩
    · obtain ⟨jump, c51⟩ := c50.branchAt (j := 51) entry .e 7 false rfl condition rfl
      exact ⟨_, test.append jump, ready.same c51 rfl rfl rfl rfl rfl rfl rfl, rfl, rfl⟩
  · obtain ⟨test, c41, zf⟩ := ready.cursor.testRegisterAt (j := 41) entry .r14 rfl rfl
    have condition : Cc.e.eval (testRegister s .r14 (sitePC initial.rip 41)).flags = spare.isNone := zf.trans flag
    cases spare
    · obtain ⟨jump, c47⟩ := c41.branchAt (j := 47) entry .e 16 true rfl condition rfl
      exact ⟨_, test.append jump, ready.same c47 rfl rfl rfl rfl rfl rfl rfl, rfl, rfl⟩
    · obtain ⟨jump, c42⟩ := c41.branchAt (j := 42) entry .e 16 false rfl condition rfl
      exact ⟨_, test.append jump, ready.same c42 rfl rfl rfl rfl rfl rfl rfl, rfl, rfl⟩

private theorem selectFree {a : Authority} {initial s : Cpu} (entry : Entry a initial) {i n : Nat}
    (ready : LoopState initial s 53 i n) (empty : s.mem.readSize .q (sentAddress initial i) = 0#64) :
    ∃ t, Replay initial.rip (continuation initial) s [event initial.rip 53] t ∧
      LoopState initial t 54 i n ∧ t.mem = s.mem ∧ SpareOK initial t (i + 1) (some (i, 0#64)) := by
  obtain ⟨move, c54⟩ := ready.cursor.moveAt (j := 54) entry .r14 .r12 3 rfl rfl
  exact ⟨_, move, ready.same c54 rfl rfl rfl rfl rfl rfl rfl, rfl,
    ⟨ready.slot, fun _ eq => Option.some.inj eq ▸ (by omega), fun _ eq => Option.some.inj eq ▸ empty⟩⟩

theorem remember_free {a : Authority} {initial s : Cpu} (entry : Entry a initial) {i n : Nat}
    (listed : i < slotCount) (ready : LoopState initial s 49 i n) (spare : Spare) (owns : SpareOK initial s i spare)
    (empty : s.mem.readSize .q (sentAddress initial i) = 0#64) :
    ∃ t, Replay initial.rip (continuation initial) s (freeTrace initial spare) t ∧
      LoopState initial t 54 i n ∧ t.mem = s.mem ∧ SpareOK initial t (i + 1) (remember spare i 0#64) := by
  obtain ⟨u, test, next, mem, reg⟩ := checkSpare entry spare false listed ready owns
  have checked := owns.transport reg (fun _ _ => by rw [mem])
  have empty' := (congrArg (·.readSize .q (sentAddress initial i)) mem).trans empty
  cases spare with
  | none =>
    obtain ⟨t, choose, done, same, picked⟩ := selectFree entry next empty'
    exact ⟨t, test.append choose, done, same.trans mem, picked⟩
  | some pair =>
    obtain ⟨j, old⟩ := pair
    have addr : u.regs.get .r14 + 64#64 = sentAddress initial j := by
      change u.regs.r14 + 64#64 = _
      rw [checked.reg]
      rfl
    obtain ⟨read, c52, zf⟩ := next.cursor.cmpAt (j := 52) entry .r14 64 5 rfl rfl
    let v := cmpWord u (u.regs.get .r14 + 64#64) (sitePC initial.rip 52)
    have sent : Replay initial.rip (continuation initial) u [sentEvent initial 51 j] v :=
      congrArg (fun p => [readEvent initial.rip 51 p 8]) addr ▸ read
    have word : Cc.e.eval v.flags = (old == 0#64) := by
      change v.flags.zf = _
      apply zf.trans
      change (u.mem.readSize .q (u.regs.get .r14 + 64#64) == 0#64) = _
      rw [addr, checked.sent (j, old) rfl]
    by_cases free : old = 0#64
    · obtain ⟨jump, c54⟩ := c52.branchAt (j := 54) entry .e 3 true rfl (word.trans (by rw [free]; rfl)) rfl
      refine ⟨v.setRip (sitePC initial.rip 54), ?_, next.same c54 rfl rfl rfl rfl rfl rfl rfl, mem, ?_⟩
      · simpa [freeTrace, free, List.append_assoc] using test.append (sent.append jump)
      · simpa [remember, free] using (checked.transport (t := v.setRip (sitePC initial.rip 54)) rfl (fun _ _ => rfl)).step
    · obtain ⟨jump, c53⟩ := c52.branchAt (j := 53) entry .e 3 false rfl
        (word.trans (beq_eq_false_iff_ne.mpr free)) rfl
      obtain ⟨t, choose, done, same, picked⟩ := selectFree entry (next.same c53 rfl rfl rfl rfl rfl rfl rfl) empty'
      have positive : (0#64) < old := by
        change 0 < old.toNat
        exact Nat.pos_of_ne_zero (fun h => free (BitVec.eq_of_toNat_eq h))
      exact ⟨t, by simpa [freeTrace, free, List.append_assoc] using test.append (sent.append (jump.append choose)),
        done, same.trans mem, by simpa [remember, positive] using picked⟩

private theorem selectLive {a : Authority} {initial s : Cpu} (entry : Entry a initial) {i n : Nat}
    (ready : LoopState initial s 47 i n) (word : s.mem.readSize .q (sentAddress initial i) = (slotData initial i).sent) :
    ∃ t, Replay initial.rip (continuation initial) s [event initial.rip 47, event initial.rip 48] t ∧
      LoopState initial t 54 i n ∧ t.mem = s.mem ∧ SpareOK initial t (i + 1) (some (i, (slotData initial i).sent)) := by
  obtain ⟨move, c48⟩ := ready.cursor.moveAt (j := 48) entry .r14 .r12 3 rfl rfl
  obtain ⟨jump, c54⟩ := c48.jumpAt (j := 54) entry 15 rfl rfl
  exact ⟨_, move.append jump, ready.same c54 rfl rfl rfl rfl rfl rfl rfl, rfl,
    ⟨ready.slot, fun _ eq => Option.some.inj eq ▸ (by omega), fun _ eq => Option.some.inj eq ▸ word⟩⟩

private theorem compareOlder {a : Authority} {initial s : Cpu} (entry : Entry a initial) {i n : Nat}
    (j : Nat) (old : Address) (ready : LoopState initial s 45 i n) (owns : SpareOK initial s i (some (j, old)))
    (prior : s.regs.rcx = old) (current : s.mem.readSize .q (sentAddress initial i) = (slotData initial i).sent) :
    ∃ t, Replay initial.rip (continuation initial) s (rankingTrace initial i old) t ∧
      LoopState initial t 54 i n ∧ t.mem = s.mem ∧
      SpareOK initial t (i + 1) (remember (some (j, old)) i (slotData initial i).sent) := by
  obtain ⟨compare, c46⟩ := ready.cursor.cmpMemoryAt (j := 46) entry .rcx .r12 64 5 true rfl rfl
  let tested := rankFlags s (s.mem.readSize .q (s.regs.get .r12 + 64#64)) s.regs.rcx (sitePC initial.rip 46)
  have addr : s.regs.get .r12 + 64#64 = sentAddress initial i := by
    change s.regs.r12 + 64#64 = _
    rw [ready.slot]
    rfl
  have compared : Replay initial.rip (continuation initial) s [sentEvent initial 45 i] tested :=
    congrArg (fun p => [readEvent initial.rip 45 p 8]) addr ▸ compare
  have decision : Cc.ae.eval tested.flags = !decide ((slotData initial i).sent < old) := by
    change (!(Flags.sub .q (s.mem.readSize .q (s.regs.get .r12 + 64#64)) s.regs.rcx s.flags).cf) = _
    rw [sub_carry, addr, current, prior]
    rfl
  by_cases lower : (slotData initial i).sent < old
  · obtain ⟨branch, c47⟩ := c46.branchAt (j := 47) entry .ae 20 false rfl (decision.trans (by simp [lower])) rfl
    obtain ⟨t, choose, done, mem, picked⟩ := selectLive entry (ready.same c47 rfl rfl rfl rfl rfl rfl rfl) current
    exact ⟨t, by simpa [rankingTrace, lower, List.append_assoc] using compared.append (branch.append choose),
      done, mem, by simpa [remember, lower] using picked⟩
  · obtain ⟨branch, c54⟩ := c46.branchAt (j := 54) entry .ae 20 true rfl (decision.trans (by simp [lower])) rfl
    refine ⟨tested.setRip (sitePC initial.rip 54), ?_, ready.same c54 rfl rfl rfl rfl rfl rfl rfl, rfl, ?_⟩
    · simpa [rankingTrace, lower] using compared.append branch
    · simpa [remember, lower] using (owns.transport (t := tested.setRip (sitePC initial.rip 54)) rfl (fun _ _ => rfl)).step

theorem remember_live {a : Authority} {initial s : Cpu} (entry : Entry a initial) {i n : Nat}
    (listed : i < slotCount) (ready : LoopState initial s 40 i n) (spare : Spare) (owns : SpareOK initial s i spare)
    (current : s.mem.readSize .q (sentAddress initial i) = (slotData initial i).sent) :
    ∃ t, Replay initial.rip (continuation initial) s (occupiedTrace initial i spare) t ∧
      LoopState initial t 54 i n ∧ t.mem = s.mem ∧
      SpareOK initial t (i + 1) (remember spare i (slotData initial i).sent) := by
  obtain ⟨u, test, next, mem, reg⟩ := checkSpare entry spare true listed ready owns
  have checked := owns.transport reg (fun _ _ => by rw [mem])
  have wordNow := (congrArg (·.readSize .q (sentAddress initial i)) mem).trans current
  cases spare with
  | none =>
    obtain ⟨t, choose, done, same, picked⟩ := selectLive entry next wordNow
    exact ⟨t, test.append choose, done, same.trans mem, picked⟩
  | some pair =>
    obtain ⟨j, old⟩ := pair
    have addr : u.regs.get .r14 + 64#64 = sentAddress initial j := by
      change u.regs.r14 + 64#64 = _
      rw [checked.reg]
      rfl
    obtain ⟨read, c43⟩ := next.cursor.loadAt (j := 43) entry .rcx .r14 64 4 rfl rfl
    let v := movePC u .rcx (u.mem.readSize .q (u.regs.get .r14 + 64#64)) (sitePC initial.rip 43)
    have readOld : Replay initial.rip (continuation initial) u [sentEvent initial 42 j] v :=
      congrArg (fun p => [readEvent initial.rip 42 p 8]) addr ▸ read
    have oldReg : v.regs.rcx = old := by
      change u.mem.readSize .q (u.regs.get .r14 + 64#64) = _
      rw [addr]
      exact checked.sent (j, old) rfl
    obtain ⟨compare, c44, zf⟩ := c43.testRegisterAt (j := 44) entry .rcx rfl rfl
    let w := testRegister v .rcx (sitePC initial.rip 44)
    have decision : Cc.e.eval w.flags = (old == 0#64) := zf.trans (congrArg (· == 0#64) oldReg)
    by_cases free : old = 0#64
    · obtain ⟨jump, c54⟩ := c44.branchAt (j := 54) entry .e 27 true rfl (decision.trans (by rw [free]; rfl)) rfl
      refine ⟨w.setRip (sitePC initial.rip 54), ?_, next.same c54 rfl rfl rfl rfl rfl rfl rfl, mem, ?_⟩
      · simpa [occupiedTrace, free, List.append_assoc] using test.append (readOld.append (compare.append jump))
      · have no : ¬(slotData initial i).sent < old := by rw [free]; exact Nat.not_lt_zero _
        simpa [remember, no] using (checked.transport (t := w.setRip (sitePC initial.rip 54)) rfl (fun _ _ => rfl)).step
    · obtain ⟨jump, c45⟩ := c44.branchAt (j := 45) entry .e 27 false rfl
        (decision.trans (beq_eq_false_iff_ne.mpr free)) rfl
      have state := next.same c45 rfl rfl rfl rfl rfl rfl rfl
      obtain ⟨t, rank, done, same, picked⟩ := compareOlder entry j old state
        (checked.transport rfl (fun _ _ => rfl)) oldReg wordNow
      refine ⟨t, ?_, done, same.trans mem, picked⟩
      simpa [occupiedTrace, free, List.append_assoc] using
        test.append (readOld.append (compare.append (jump.append rank)))

end Discv5.ChallengeFind.X86_64
