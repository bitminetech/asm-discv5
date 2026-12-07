import Proofs.Discv5ChallengeFindARM64Step

namespace Discv5.ChallengeFind.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (saveOrder savedBytes saved_length slot slot_second saved_pair loadPair load_offset
  load_last sp_aligned)
open Discv5.Model.NodeCount.ARM64 (writeAt write_other)

set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 350000

def restoreSite (n : Nat) : Site := ⟨(58 + n) % 65, Nat.mod_lt _ (by decide)⟩

def restoreEvent (s : State) (n : Nat) : Access :=
  ⟨sitePC s.pc (restoreSite n), some (slot (stack s).base (2 * (5 - n)), 16), none⟩

def restoreTrace (s : State) : Nat → List Access
  | 0 => []
  | n + 1 => restoreTrace s n ++ [restoreEvent s n]

def restoreBody (initial first : State) : Nat → State
  | 0 => first
  | n + 1 =>
    let s := restoreBody initial first n
    let k := 5 - n
    ((s.writeReg64 (saveOrder k).1 (initial.readReg64 (saveOrder k).1)).writeReg64
      (saveOrder k).2 (initial.readReg64 (saveOrder k).2)).setPC (sitePC initial.pc (restoreSite (n + 1)))

private theorem restore_encoding (n : Nat) (hn : n < 5) :
    instructions[(restoreSite n).val]! =
      .ldp .W64 false (saveOrder (5 - n)).1 (saveOrder (5 - n)).2
        (.Offset .sp (BitVec.ofNat 64 (16 * (5 - n)))) := by
  have options : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem restore_advance (base : Address) (n : Nat) (hn : n < 5) :
    sitePC base (restoreSite n) + 4#64 = sitePC base (restoreSite (n + 1)) := by
  apply site_add
  unfold restoreSite
  change BitVec.ofNat 64 (4 * ((58 + n)%65)) + BitVec.ofNat 64 4 =
    BitVec.ofNat 64 (4 * ((58 + (n + 1))%65))
  rw [← BitVec.ofNat_add, Nat.mod_eq_of_lt (by omega : 58 + n < 65),
    Nat.mod_eq_of_lt (by omega : 58 + (n + 1) < 65)]
  congr 1

private theorem core_pair (s : State) (r q : BitVec 5) (v w pc : Address)
    (rScratch : clobbered r = true) (qScratch : clobbered q = true) :
    CoreFrame s (((s.writeReg64 (.gpr r) v).writeReg64 (.gpr q) w).setPC pc) := by
  refine ⟨rfl, ?_⟩
  intro i keep
  have apart (k : BitVec 5) (scratch : clobbered k = true) : i ≠ k := by
    intro same
    subst i
    rw [scratch] at keep
    contradiction
  exact (write_other (s.writeReg64 (.gpr r) v) q i w pc (apart q qScratch)).trans
    (write_other s r i v pc (apart r rScratch))

private theorem restore_core {initial first : State} (n : Nat) (inside : n < 5) :
    CoreFrame (restoreBody initial first n) (restoreBody initial first (n + 1)) := by
  have pair : ∃ a b : BitVec 5, saveOrder (5 - n) = (.gpr a, .gpr b) ∧ clobbered a = true ∧ clobbered b = true := by
    have options : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases options with rfl | rfl | rfl | rfl | rfl
    · exact ⟨27, 28, rfl, rfl, rfl⟩
    · exact ⟨25, 26, rfl, rfl, rfl⟩
    · exact ⟨23, 24, rfl, rfl, rfl⟩
    · exact ⟨21, 22, rfl, rfl, rfl⟩
    · exact ⟨19, 20, rfl, rfl, rfl⟩
  obtain ⟨a, b, eq, ha, hb⟩ := pair
  rw [restoreBody, eq]
  exact core_pair _ a b _ _ _ ha hb

private theorem restore_step {initial first : State} (entry : Entry initial) (n : Nat) (hn : n < 5)
    (cursor : Cursor initial (restoreSite n) (restoreBody initial first n)) :
    Replay initial.pc (returnPC initial) (restoreBody initial first n) [restoreEvent initial n]
      (restoreBody initial first (n + 1)) ∧ Cursor initial (restoreSite (n + 1)) (restoreBody initial first (n + 1)) := by
  let s := restoreBody initial first n
  let k := 5 - n
  have sp : s.sp = (stack initial).base := cursor.sp
  have km : k ≤ 5 := by omega
  have baseAddress : s.sp + BitVec.ofNat 64 (16 * k) = slot (stack initial).base (2 * k) := by
    rw [sp, slot, show 16 * k = 8 * (2 * k) by omega]
  have firstRead : s.mem.canRead (s.sp + BitVec.ofNat 64 (16 * k)) 8 = true := by
    rw [baseAddress, slot]
    exact ((cursor.mem.stackWord entry (8 * (2 * k)) (by omega)).1).trans (saved_readable entry 6 (by omega))
  have secondRead : s.mem.canRead (s.sp + BitVec.ofNat 64 (16 * k) + 8) 8 = true := by
    change s.mem.canRead (s.sp + BitVec.ofNat 64 (16 * k) + 8#64) 8 = true
    rw [baseAddress, slot_second, slot]
    exact ((cursor.mem.stackWord entry (8 * (2 * k + 1)) (by omega)).1).trans (saved_readable entry 6 (by omega))
  have aligned : s.spAligned = true :=
    sp_aligned (by rw [sp]; exact stack_aligned entry)
  have effect : (program initial.pc).evalInst instructions[(restoreSite n).val]! s =
      restoreBody initial first (n + 1) := by
    rw [restore_encoding n hn, eval_shared, load_offset _ _ _ _ _ aligned firstRead secondRead]
    unfold loadPair
    rw [baseAddress]
    change ((s.writeReg64 (saveOrder k).1 (s.mem.read64 (slot (stack initial).base (2 * k)))).writeReg64
      (saveOrder k).2 (s.mem.read64 (slot (stack initial).base (2 * k) + 8#64))).advancePC = _
    rw [slot_second]
    have readA := (cursor.mem.stackWord entry (8 * (2 * k)) (by omega)).2
    have readB := (cursor.mem.stackWord entry (8 * (2 * k + 1)) (by omega)).2
    change s.mem.read64 (slot (stack initial).base (2 * k)) = _ at readA
    change s.mem.read64 (slot (stack initial).base (2 * k + 1)) = _ at readB
    rw [readA, readB]
    obtain ⟨a, b⟩ := saved_pair initial 6 (by decide) (k := k) (by omega)
    change (spilled initial).read64 (slot (stack initial).base (2 * k)) = _ at a
    change (spilled initial).read64 (slot (stack initial).base (2 * k + 1)) = _ at b
    simp only [slot] at a b
    rw [a, b]
    have pc : s.pc + 4#64 = sitePC initial.pc (restoreSite (n + 1)) :=
      cursor.pc.symm ▸ restore_advance initial.pc n hn
    change ((s.writeReg64 (saveOrder k).1 (initial.readReg64 (saveOrder k).1)).writeReg64
      (saveOrder k).2 (initial.readReg64 (saveOrder k).2)).setPC (s.pc + 4#64) = _
    rw [pc]
    rfl
  have obs : observe s instructions[(restoreSite n).val]! = restoreEvent initial n := by
    rw [restore_encoding n hn]
    change (⟨s.pc, some (s.sp + BitVec.ofNat 64 (16 * k), 16), none⟩ : Access) = _
    rw [cursor.pc, baseAddress]
    rfl
  have stays (w : State) (p : Address) :
      (w.writeReg64 (saveOrder k).1 (initial.readReg64 (saveOrder k).1) |>.writeReg64 (saveOrder k).2
        (initial.readReg64 (saveOrder k).2) |>.setPC p).sp = w.sp ∧
      (w.writeReg64 (saveOrder k).1 (initial.readReg64 (saveOrder k).1) |>.writeReg64 (saveOrder k).2
        (initial.readReg64 (saveOrder k).2) |>.setPC p).mem = w.mem := by
    have options : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases options with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  have stable := stays s (sitePC initial.pc (restoreSite (n + 1)))
  have frame := restore_core (initial := initial) (first := first) n hn
  exact ⟨cursor.instruction entry effect obs,
    rfl, frame.live.trans cursor.live, stable.2.symm ▸ cursor.mem, stable.1.trans cursor.sp, cursor.frame.trans frame⟩

theorem popBody {initial first : State} (entry : Entry initial) (cursor : Cursor initial 58 first) (n : Nat)
    (within : n ≤ 5) :
    Replay initial.pc (returnPC initial) first (restoreTrace initial n) (restoreBody initial first n) ∧
      Cursor initial (restoreSite n) (restoreBody initial first n) := by
  induction n with
  | zero => exact ⟨.done _, cursor⟩
  | succ n ih =>
    obtain ⟨prefixRun, next⟩ := ih (by omega)
    obtain ⟨one, last⟩ := restore_step entry n (by omega) next
    exact ⟨prefixRun.append one, last⟩

def finishTrace (s : State) : List Access :=
  restoreTrace s 5 ++ [⟨sitePC s.pc 63, some ((stack s).base, 16), none⟩,
    ⟨sitePC s.pc 64, none, none⟩]

def returnReady (initial s : State) : State :=
  (((s.writeReg64 .sp initial.sp).writeReg64 (.gpr 29) (initial.readReg64 (.gpr 29))).writeReg64
    .lr (returnPC initial)).setPC (sitePC initial.pc 64)

private theorem topPair {initial s : State} (entry : Entry initial) (cursor : Cursor initial 63 s) :
    Replay initial.pc (returnPC initial) s [⟨sitePC initial.pc 63, some ((stack initial).base, 16), none⟩]
      (returnReady initial s) := by
  have aligned : s.spAligned = true := sp_aligned (by rw [cursor.sp]; exact stack_aligned entry)
  have left : s.mem.canRead s.sp 8 = true := by
    rw [cursor.sp]
    have grant := saved_readable entry 6 (k := 0) (by decide)
    change (spilled initial).canRead ((stack initial).base + 0#64) 8 = true at grant
    simpa only [BitVec.add_zero] using ((cursor.mem.stackWord entry 0 (by decide)).1.trans grant)
  have right : s.mem.canRead (s.sp + 8) 8 = true := by
    rw [cursor.sp]
    exact (cursor.mem.stackWord entry 8 (by decide)).1.trans (saved_readable entry 6 (k := 1) (by decide))
  have effect : (program initial.pc).evalInst instructions[63]! s = returnReady initial s := by
    change (program initial.pc).evalInst (.ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 96)) s = _
    rw [eval_shared, load_last _ _ aligned left right]
    unfold loadPair
    have restoreSP : s.sp + 96#64 = initial.sp := by
      rw [cursor.sp]
      exact BitVec.sub_add_cancel _ _
    have pair := saved_pair initial 6 (by decide) (k := 0) (by decide)
    have a : (spilled initial).read64 (stack initial).base = initial.readReg64 (.gpr 29) := by
      have x := pair.1
      change (spilled initial).read64 ((stack initial).base + 0#64) = _ at x
      simpa only [BitVec.add_zero] using x
    have b : (spilled initial).read64 ((stack initial).base + 8#64) = returnPC initial := pair.2
    change (((s.writeReg64 .sp (s.sp + 96#64)).writeReg64 (.gpr 29) (s.mem.read64 s.sp)).writeReg64 .lr
      (s.mem.read64 (s.sp + 8#64))).advancePC = _
    have readA := (cursor.mem.stackWord entry 0 (by decide)).2
    have readB := (cursor.mem.stackWord entry 8 (by decide)).2
    simp only [BitVec.add_zero] at readA
    rw [restoreSP, cursor.sp, readA, readB, a, b]
    change _ = _
    have pc := site_add initial.pc 63 64 4#64 rfl
    unfold returnReady
    exact congrArg (fun x : Address => (((s.writeReg64 .sp initial.sp).writeReg64 (.gpr 29)
      (initial.readReg64 (.gpr 29))).writeReg64 .lr (returnPC initial)).setPC x) (cursor.pc.symm ▸ pc)
  have obs : observe s instructions[63]! = ⟨sitePC initial.pc 63, some ((stack initial).base, 16), none⟩ := by
    change (⟨s.pc, some (s.sp, 16), none⟩ : Access) = _
    rw [cursor.pc, cursor.sp]
  exact cursor.instruction entry effect obs

def Nonvolatile (s t : State) : Prop :=
  ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 30 →
    t.readReg64 (.gpr r) = s.readReg64 (.gpr r)

structure Restored (s t : State) (firstMemory : Memory) : Prop where
  returnPC : t.pc = ARM64.returnPC s
  stack : t.sp = s.sp
  memory : t.mem = firstMemory
  live : t.status = .Running
  preserved : CoreFrame s t
  registers : Nonvolatile s t

theorem finish {initial first : State} (entry : Entry initial) (cursor : Cursor initial 58 first) :
    ∃ t, Replay initial.pc (returnPC initial) first (finishTrace initial) t ∧ Restored initial t first.mem ∧
      t.readReg64 .x0 = first.readReg64 .x0 := by
  obtain ⟨pops, c63⟩ := popBody entry cursor 5 (by decide)
  let mid := restoreBody initial first 5
  let prepared := returnReady initial mid
  let t := prepared.setPC (returnPC initial)
  have c63' : Cursor initial 63 mid := c63
  have top := topPair entry c63'
  have loaded : ImageLoaded initial.pc prepared.mem := c63'.mem.caller entry
  have lr : prepared.readReg64 .lr = returnPC initial := rfl
  have lastStep : (program initial.pc).evalInst instructions[64]! prepared = t := by
    change prepared.setPC (prepared.readReg64 .lr) = _
    rw [lr]
  have last := retire_at entry 64 loaded cursor.live rfl lastStep
  have prepFrame : CoreFrame mid prepared := by
    refine ⟨rfl, ?_⟩
    intro r keep
    have apart (k : BitVec 5) (scratch : clobbered k = true) : r ≠ k := by
      intro same
      subst r
      rw [scratch] at keep
      contradiction
    exact (write_other _ 30 r _ _ (apart 30 rfl)).trans (write_other _ 29 r _ _ (apart 29 rfl))
  refine ⟨t, pops.append (top.append last), ⟨rfl, rfl, rfl, cursor.live,
    c63'.frame.trans (prepFrame.trans (core_pc prepared _)), ?_⟩, rfl⟩
  intro i low high
  have n : i.toNat = 19 ∨ i.toNat = 20 ∨ i.toNat = 21 ∨ i.toNat = 22 ∨ i.toNat = 23 ∨
    i.toNat = 24 ∨ i.toNat = 25 ∨ i.toNat = 26 ∨ i.toNat = 27 ∨ i.toNat = 28 ∨
    i.toNat = 29 ∨ i.toNat = 30 := by omega
  rcases n with value | value | value | value | value | value | value | value | value | value | value | value
  · have eq : i = 19#5 := BitVec.eq_of_toNat_eq value
    rw [eq]
    rfl
  · have eq : i = 20#5 := BitVec.eq_of_toNat_eq value
    rw [eq]
    rfl
  · have eq : i = 21#5 := BitVec.eq_of_toNat_eq value
    rw [eq]
    rfl
  · have eq : i = 22#5 := BitVec.eq_of_toNat_eq value
    rw [eq]
    rfl
  · have eq : i = 23#5 := BitVec.eq_of_toNat_eq value
    rw [eq]
    rfl
  · have eq : i = 24#5 := BitVec.eq_of_toNat_eq value
    rw [eq]
    rfl
  · have eq : i = 25#5 := BitVec.eq_of_toNat_eq value
    rw [eq]
    rfl
  · have eq : i = 26#5 := BitVec.eq_of_toNat_eq value
    rw [eq]
    rfl
  · have eq : i = 27#5 := BitVec.eq_of_toNat_eq value
    rw [eq]
    rfl
  · have eq : i = 28#5 := BitVec.eq_of_toNat_eq value
    rw [eq]
    rfl
  · have eq : i = 29#5 := BitVec.eq_of_toNat_eq value
    rw [eq]
    rfl
  · have eq : i = 30#5 := BitVec.eq_of_toNat_eq value
    rw [eq]
    rfl

end Discv5.ChallengeFind.ARM64
