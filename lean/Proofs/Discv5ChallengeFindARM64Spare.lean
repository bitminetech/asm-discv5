import Proofs.Discv5ChallengeFindARM64Expiry
import Proofs.Discv5ChallengeFindARM64Advance

namespace Discv5.ChallengeFind.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt write_same write_other)
open Discv5.Model.Closer.ARM64 (compareFlags)

set_option maxRecDepth 5000
set_option maxHeartbeats 1400000

abbrev Spare := Option (Nat × Address)

structure SpareOK (initial s : State) (index : Nat) (spare : Spare) : Prop where
  reg : s.readReg64 (.gpr 24) = spareAddress initial spare
  before : ∀ pair, spare = some pair → pair.1 < index
  sent : ∀ pair, spare = some pair → s.mem.read64 (sentAddress initial pair.1) = pair.2

theorem SpareOK.transport {initial s t : State} {index : Nat} {spare : Spare}
    (valid : SpareOK initial s index spare) (reg : t.readReg64 (.gpr 24) = s.readReg64 (.gpr 24))
    (mem : t.mem = s.mem) : SpareOK initial t index spare :=
  ⟨reg.trans valid.reg, valid.before, fun pair eq => mem.symm ▸ valid.sent pair eq⟩

theorem SpareOK.afterExpiry {initial s t : State} {index : Nat} {spare : Spare}
    (entry : Entry initial) (listed : index < slotCount) (valid : SpareOK initial s index spare)
    (reg : t.readReg64 (.gpr 24) = s.readReg64 (.gpr 24))
    (mem : t.mem = sentAfter initial s.mem index) : SpareOK initial t index spare := by
  refine ⟨reg.trans valid.reg, valid.before, ?_⟩
  intro pair eq
  have earlier := valid.before pair eq
  rw [mem, sentAfter]
  split
  · rw [clear_read_sent entry listed (by omega), if_neg (show pair.1 ≠ index by omega)]
    exact valid.sent pair eq
  · exact valid.sent pair eq

theorem SpareOK.step {initial s : State} {index : Nat} {spare : Spare}
    (valid : SpareOK initial s index spare) : SpareOK initial s (index + 1) spare :=
  ⟨valid.reg, fun _ eq => Nat.lt_succ_of_lt (valid.before _ eq), valid.sent⟩

private theorem slot_nonzero {s : State} (entry : Entry s) {i : Nat} (listed : i < slotCount) :
    slotAddress (table s) i ≠ 0#64 := by
  intro eq
  have h := table_offset_nat entry listed (off := 0) (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, eq] at h
  have zero : (table s).toNat = 0 := by change 0 = _ at h; omega
  exact entry.tableNonzero (BitVec.eq_of_toNat_eq zero)

def freeTrace (s : State) (spare : Spare) : List Access :=
  [event s.pc 48] ++ match spare with
    | none => [event s.pc 51]
    | some (j, previous) => [sentEvent s 49 j, event s.pc 50] ++
        if previous = 0 then [] else [event s.pc 51]

def rankingTrace (s : State) (i : Nat) (old : Address) : List Access :=
  [sentEvent s 43 i, event s.pc 44, event s.pc 45] ++
    if (slotData s i).sent < old then [event s.pc 46, event s.pc 47] else []

def occupiedTrace (s : State) (i : Nat) (spare : Spare) : List Access :=
  [event s.pc 40] ++ match spare with
    | none => [event s.pc 46, event s.pc 47]
    | some (j, previous) => [sentEvent s 41 j, event s.pc 42] ++
        if previous = 0 then []
        else rankingTrace s i previous

private theorem updateFree {initial s : State} (entry : Entry initial) {index n : Nat}
    (ready : LoopState initial s 51 index n) (empty : s.mem.read64 (sentAddress initial index) = 0#64) :
    ∃ t, Replay initial.pc (returnPC initial) s [event initial.pc 51] t ∧
      LoopState initial t 52 index n ∧ t.mem = s.mem ∧ SpareOK initial t (index + 1) (some (index, 0#64)) := by
  obtain ⟨move, next⟩ := ready.cursor.moveAt (j := 52) entry 24 22 (by decide) (by decide) rfl rfl
  let t := writeAt s 24 (s.readReg64 (.gpr 22)) (sitePC initial.pc 52)
  refine ⟨t, move, ⟨next, ready.needle, ready.endpoint, ready.fallback, ready.slot, ready.count, ready.clock⟩,
    rfl, ?_⟩
  refine ⟨(write_same _ _ _ _ (by decide)).trans ready.slot, ?_, ?_⟩
  · intro pair eq
    obtain rfl := Option.some.inj eq
    omega
  · intro pair eq
    obtain rfl := Option.some.inj eq
    exact empty

theorem remember_free {initial s : State} (entry : Entry initial) {index n : Nat}
    (listed : index < slotCount) (ready : LoopState initial s 48 index n)
    (spare : Spare) (invariant : SpareOK initial s index spare)
    (empty : s.mem.read64 (sentAddress initial index) = 0#64) :
    ∃ t, Replay initial.pc (returnPC initial) s (freeTrace initial spare) t ∧
      LoopState initial t 52 index n ∧ t.mem = s.mem ∧
      SpareOK initial t (index + 1) (remember spare index 0#64) := by
  cases spare with
  | none =>
    have check : (s.readReg .W64 (.gpr 24) == 0#64) = true := by
      change (s.readReg64 (.gpr 24) == 0#64) = _
      rw [invariant.reg]
      rfl
    obtain ⟨jump, next⟩ := ready.cursor.cbzAt (j := 51) entry .W64 24 12 true rfl check rfl
    obtain ⟨t, update, exit, mem, spare⟩ := updateFree entry (ready.pc next) empty
    exact ⟨t, jump.append update, exit, mem, spare⟩
  | some pair =>
    obtain ⟨j, old⟩ := pair
    have before : j < index := invariant.before _ rfl
    have known : s.readReg64 (.gpr 24) = slotAddress (table initial) j := invariant.reg
    have check : (s.readReg .W64 (.gpr 24) == 0#64) = false := by
      change (s.readReg64 (.gpr 24) == 0#64) = _
      rw [known]
      exact beq_eq_false_iff_ne.mpr (slot_nonzero entry (by omega))
    obtain ⟨jump, next⟩ := ready.cursor.cbzAt (j := 49) entry .W64 24 12 false rfl check rfl
    let a := s.setPC (sitePC initial.pc 49)
    have addr : a.readReg64 (.gpr 24) + 64#64 = sentAddress initial j := by
      change s.readReg64 (.gpr 24) + 64#64 = _
      rw [known]
      rfl
    obtain ⟨read, c50⟩ := next.loadWordAt (j := 50) entry 10 24 64 (sentAddress initial j)
      (by decide) (by decide) addr (next.mem.sentReadable entry (by omega)) rfl rfl
    let b := writeAt a 10 (a.mem.read64 (sentAddress initial j)) (sitePC initial.pc 50)
    have word : b.readReg .W64 (.gpr 10) = old := by
      change b.readReg64 (.gpr 10) = old
      have stored : b.readReg64 (.gpr 10) = a.mem.read64 (sentAddress initial j) :=
        write_same a 10 (a.mem.read64 (sentAddress initial j)) (sitePC initial.pc 50) (by decide)
      have val : a.mem.read64 (sentAddress initial j) = old := invariant.sent (j, old) rfl
      exact stored.trans val
    have loop := (ready.pc next).scratch _ (by decide) c50
    by_cases zero : old = 0
    · have checkOld : (b.readReg .W64 (.gpr 10) == 0#64) = true := by rw [word, zero]; rfl
      obtain ⟨branch, c52⟩ := c50.cbzAt (j := 52) entry .W64 10 8 true rfl checkOld rfl
      refine ⟨_, ?_, loop.pc c52, rfl, ?_⟩
      · simpa only [freeTrace, zero, if_pos rfl, List.append_nil, sentEvent, event, List.append_assoc]
          using jump.append (read.append branch)
      · have choice : remember (some (j, old)) index 0#64 = some (j, old) := by simp [remember, zero]
        rw [choice]
        exact (invariant.transport
          (t := b.setPC (sitePC initial.pc 52))
          (write_other a 10 24 (a.mem.read64 (sentAddress initial j)) (sitePC initial.pc 50) (by decide)) rfl).step
    · have checkOld : (b.readReg .W64 (.gpr 10) == 0#64) = false := by rw [word]; exact beq_eq_false_iff_ne.mpr zero
      obtain ⟨branch, c51⟩ := c50.cbzAt (j := 51) entry .W64 10 8 false rfl checkOld rfl
      obtain ⟨t, update, exit, mem, spare⟩ := updateFree entry (loop.pc c51) empty
      refine ⟨t, ?_, exit, mem, ?_⟩
      · simpa only [freeTrace, if_neg zero, sentEvent, event, List.append_assoc] using
          jump.append (read.append (branch.append update))
      · have positive : (0#64) < old := by
          change 0 < old.toNat
          exact Nat.pos_of_ne_zero (fun h => zero (BitVec.eq_of_toNat_eq h))
        simpa only [remember, if_pos positive] using spare

private theorem updateLive {initial s : State} (entry : Entry initial) {index n : Nat}
    (ready : LoopState initial s 46 index n)
    (word : s.mem.read64 (sentAddress initial index) = (slotData initial index).sent) :
    ∃ t, Replay initial.pc (returnPC initial) s [event initial.pc 46, event initial.pc 47] t ∧
      LoopState initial t 52 index n ∧ t.mem = s.mem ∧
      SpareOK initial t (index + 1) (some (index, (slotData initial index).sent)) := by
  obtain ⟨move, next⟩ := ready.cursor.moveAt (j := 47) entry 24 22 (by decide) (by decide) rfl rfl
  obtain ⟨jump, finish⟩ := next.jumpAt (j := 52) entry 20 rfl rfl
  refine ⟨_, move.append jump, ⟨finish, ready.needle, ready.endpoint, ready.fallback, ready.slot, ready.count, ready.clock⟩,
    rfl, ⟨(write_same _ _ _ _ (by decide)).trans ready.slot, ?_, ?_⟩⟩
  · intro pair eq
    obtain rfl := Option.some.inj eq
    omega
  · intro pair eq
    obtain rfl := Option.some.inj eq
    exact word

private theorem compareOlder {initial s : State} (entry : Entry initial) {index n : Nat}
    (listed : index < slotCount) (ready : LoopState initial s 43 index n) (j : Nat) (old : Address)
    (invariant : SpareOK initial s index (some (j, old)))
    (oldReg : s.readReg64 (.gpr 10) = old)
    (current : s.mem.read64 (sentAddress initial index) = (slotData initial index).sent) :
    ∃ t, Replay initial.pc (returnPC initial) s (rankingTrace initial index old) t ∧
      LoopState initial t 52 index n ∧ t.mem = s.mem ∧
      SpareOK initial t (index + 1) (remember (some (j, old)) index (slotData initial index).sent) := by
  have source : s.readReg64 (.gpr 22) + 64#64 = sentAddress initial index := by rw [ready.slot]; rfl
  obtain ⟨reload, c44⟩ := ready.cursor.loadWordAt (j := 44) entry 9 22 64 (sentAddress initial index)
    (by decide) (by decide) source (ready.cursor.mem.sentReadable entry listed) rfl rfl
  let d := writeAt s 9 (s.mem.read64 (sentAddress initial index)) (sitePC initial.pc 44)
  obtain ⟨compare, c45⟩ := c44.compareAt (j := 45) entry (.gpr 9) (.gpr 10) rfl rfl
  let flags := (d.setPState (compareFlags (d.readReg64 (.gpr 9)) (d.readReg64 (.gpr 10)))).setPC
    (sitePC initial.pc 45)
  have stamp : d.readReg64 (.gpr 9) = (slotData initial index).sent :=
    (write_same s 9 (s.mem.read64 (sentAddress initial index)) (sitePC initial.pc 44) (by decide)).trans current
  have previous : d.readReg64 (.gpr 10) = old :=
    (write_other s 9 10 (s.mem.read64 (sentAddress initial index)) (sitePC initial.pc 44) (by decide)).trans oldReg
  have test : ConditionHolds .CS flags.pstate = decide (old.toNat ≤ (slotData initial index).sent.toNat) := by
    change ConditionHolds .CS (compareFlags (d.readReg64 (.gpr 9)) (d.readReg64 (.gpr 10))) = _
    rw [compare_cs, stamp, previous]
  have checked := (ready.scratch _ (by decide) c44).transfer c45 (fun _ _ _ => rfl)
  by_cases replace : (slotData initial index).sent < old
  · have fall : decide (old.toNat ≤ (slotData initial index).sent.toNat) = false := by
      change (slotData initial index).sent.toNat < old.toNat at replace
      exact decide_eq_false (by omega)
    obtain ⟨choose, c46⟩ := c45.condAt (j := 46) entry .CS 28 false rfl (test.trans fall) rfl
    obtain ⟨t, update, exit, mem, spare⟩ := updateLive entry (checked.pc c46) current
    refine ⟨t, ?_, exit, mem, ?_⟩
    · simpa only [rankingTrace, if_pos replace, sentEvent, event, List.append_assoc] using
        reload.append (compare.append (choose.append update))
    · simpa only [remember, if_pos replace] using spare
  · have taken : decide (old.toNat ≤ (slotData initial index).sent.toNat) = true := by
      change ¬ (slotData initial index).sent.toNat < old.toNat at replace
      exact decide_eq_true (by omega)
    obtain ⟨skip, c52⟩ := c45.condAt (j := 52) entry .CS 28 true rfl (test.trans taken) rfl
    refine ⟨_, ?_, checked.pc c52, rfl, ?_⟩
    · simpa only [rankingTrace, if_neg replace, sentEvent, event, List.append_nil,
        List.append_assoc] using reload.append (compare.append skip)
    · have keep : flags.readReg64 (.gpr 24) = s.readReg64 (.gpr 24) :=
        write_other s 9 24 (s.mem.read64 (sentAddress initial index)) (sitePC initial.pc 44) (by decide)
      simpa only [remember, if_neg replace] using
        (invariant.transport (t := flags.setPC (sitePC initial.pc 52)) keep rfl).step

theorem remember_live {initial s : State} (entry : Entry initial) {index n : Nat}
    (listed : index < slotCount) (ready : LoopState initial s 40 index n)
    (spare : Spare) (invariant : SpareOK initial s index spare)
    (current : s.mem.read64 (sentAddress initial index) = (slotData initial index).sent) :
    ∃ t, Replay initial.pc (returnPC initial) s (occupiedTrace initial index spare) t ∧
      LoopState initial t 52 index n ∧ t.mem = s.mem ∧
      SpareOK initial t (index + 1) (remember spare index (slotData initial index).sent) := by
  cases spare with
  | none =>
    have check : (s.readReg .W64 (.gpr 24) == 0#64) = true := by
      change (s.readReg64 (.gpr 24) == 0#64) = _
      rw [invariant.reg]
      rfl
    obtain ⟨jump, next⟩ := ready.cursor.cbzAt (j := 46) entry .W64 24 24 true rfl check rfl
    obtain ⟨t, update, exit, mem, spare⟩ := updateLive entry (ready.pc next) current
    exact ⟨t, jump.append update, exit, mem, spare⟩
  | some pair =>
    obtain ⟨j, old⟩ := pair
    have before : j < index := invariant.before _ rfl
    have known : s.readReg64 (.gpr 24) = slotAddress (table initial) j := invariant.reg
    have check : (s.readReg .W64 (.gpr 24) == 0#64) = false := by
      change (s.readReg64 (.gpr 24) == 0#64) = _
      rw [known]
      exact beq_eq_false_iff_ne.mpr (slot_nonzero entry (by omega))
    obtain ⟨jump, c41⟩ := ready.cursor.cbzAt (j := 41) entry .W64 24 24 false rfl check rfl
    let a := s.setPC (sitePC initial.pc 41)
    have addr : a.readReg64 (.gpr 24) + 64#64 = sentAddress initial j := by
      change s.readReg64 (.gpr 24) + 64#64 = _
      rw [known]
      rfl
    obtain ⟨read, c42⟩ := c41.loadWordAt (j := 42) entry 10 24 64 (sentAddress initial j)
      (by decide) (by decide) addr (c41.mem.sentReadable entry (by omega)) rfl rfl
    let b := writeAt a 10 (a.mem.read64 (sentAddress initial j)) (sitePC initial.pc 42)
    have word : b.readReg .W64 (.gpr 10) = old := by
      change b.readReg64 (.gpr 10) = old
      have stored : b.readReg64 (.gpr 10) = a.mem.read64 (sentAddress initial j) :=
        write_same a 10 (a.mem.read64 (sentAddress initial j)) (sitePC initial.pc 42) (by decide)
      have val : a.mem.read64 (sentAddress initial j) = old := invariant.sent (j, old) rfl
      exact stored.trans val
    have loop := (ready.pc c41).scratch _ (by decide) c42
    by_cases zero : old = 0
    · have checkOld : (b.readReg .W64 (.gpr 10) == 0#64) = true := by rw [word, zero]; rfl
      obtain ⟨branch, c52⟩ := c42.cbzAt (j := 52) entry .W64 10 40 true rfl checkOld rfl
      refine ⟨_, ?_, loop.pc c52, rfl, ?_⟩
      · simpa only [occupiedTrace, zero, if_pos rfl, List.append_nil, sentEvent, event, List.append_assoc]
          using jump.append (read.append branch)
      · have choice : remember (some (j, old)) index (slotData initial index).sent = some (j, old) := by
          change (if (slotData initial index).sent < old then some (index, (slotData initial index).sent)
            else some (j, old)) = some (j, old)
          rw [if_neg (show ¬ (slotData initial index).sent < old by rw [zero]; exact Nat.not_lt_zero _)]
        rw [choice]
        exact (invariant.transport
          (t := b.setPC (sitePC initial.pc 52))
          (write_other a 10 24 (a.mem.read64 (sentAddress initial j)) (sitePC initial.pc 42) (by decide)) rfl).step
    · have checkOld : (b.readReg .W64 (.gpr 10) == 0#64) = false := by rw [word]; exact beq_eq_false_iff_ne.mpr zero
      obtain ⟨branch, c43⟩ := c42.cbzAt (j := 43) entry .W64 10 40 false rfl checkOld rfl
      let c := b.setPC (sitePC initial.pc 43)
      have regs : LoopState initial c 43 index n := loop.pc c43
      have keep : c.readReg64 (.gpr 24) = s.readReg64 (.gpr 24) :=
        write_other a 10 24 (a.mem.read64 (sentAddress initial j)) (sitePC initial.pc 42) (by decide)
      obtain ⟨t, rank, exit, mem, spare⟩ :=
        compareOlder entry listed regs j old (invariant.transport keep rfl) word current
      exact ⟨t, by simpa only [occupiedTrace, if_neg zero, sentEvent, event, List.append_assoc] using
        jump.append (read.append (branch.append rank)), exit, mem, spare⟩

end Discv5.ChallengeFind.ARM64
