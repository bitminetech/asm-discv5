import Proofs.Discv5RequestMatchARM64Prepare
import Proofs.Discv5IPLANARM64

namespace Discv5.RequestMatch.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt write_other write_same)

set_option maxRecDepth 4096
set_option maxHeartbeats 1400000
set_option linter.unusedSimpArgs false

def fieldEvent (s : State) (site : Site) (index : Nat) (offset : Address) (bytes : Nat) : Access :=
  ⟨sitePC s.pc site, some (slotAddress (table s) index + offset, bytes), none⟩

def active (s : State) (index : Nat) : Bool := (slotData s index).marker != 0#8
def kindMatches (s : State) (index : Nat) : Bool := (slotData s index).kind.zeroExtend 64 == (query s).kind
def idWordMatches (s : State) (index : Nat) : Bool := (slotData s index).requestId == (query s).requestId

def eligible (s : State) (index : Nat) : Bool :=
  active s index && kindMatches s index && idWordMatches s index

def guardTrace (s : State) (index : Nat) : List Access :=
  [fieldEvent s 18 index 124 1, event s.pc 19] ++
  if active s index then
    [fieldEvent s 20 index 125 1, event s.pc 21, event s.pc 22] ++
    if kindMatches s index then [fieldEvent s 23 index 104 8, event s.pc 24, event s.pc 25] else []
  else []

theorem LoopState.transfer {initial s t : State} {i j : Site} {index count : Nat}
    (ready : LoopState initial s i index count) (c : Cursor initial j t)
    (same : ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 28 →
      t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) : LoopState initial t j index count := by
  exact ⟨c, (same 19 (by decide) (by decide)).trans ready.needle,
    (same 20 (by decide) (by decide)).trans ready.requestId,
    (same 21 (by decide) (by decide)).trans ready.kind,
    (same 28 (by decide) (by decide)).trans ready.scratch,
    (same 22 (by decide) (by decide)).trans ready.slot,
    (same 23 (by decide) (by decide)).trans ready.count⟩

theorem LoopState.transferWrite {initial s : State} {i j : Site} {index count : Nat}
    (ready : LoopState initial s i index count) (r : BitVec 5) (small : r.toNat < 19) (v : Address)
    (c : Cursor initial j (writeAt s r v (sitePC initial.pc j))) :
    LoopState initial (writeAt s r v (sitePC initial.pc j)) j index count := by
  apply ready.transfer c
  intro q lower _
  exact write_other s r q _ _ (fun h => by rw [← h] at small; omega)

private def compared (s : State) (reg : BitVec 5) (pc : Address) : State :=
  (s.setPState (AddWithCarry64 (s.readReg64 (.gpr 9)) (~~~s.readReg64 (.gpr reg)) true).2).setPC pc

private theorem compareAt {initial s : State} {i j : Site} (entry : Entry initial) (c : Cursor initial i s)
    (reg : BitVec 5) (code : instructions[i.val]! = .addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr reg) .LSL 0)
    (next : BitVec.ofNat 64 (4 * i.val) + 4#64 = BitVec.ofNat 64 (4 * j.val)) :
    let t := compared s reg (sitePC initial.pc j)
    Replay initial.pc (returnPC initial) s [event initial.pc i] t ∧ Cursor initial j t ∧
      t.pstate.z = (s.readReg64 (.gpr 9) == s.readReg64 (.gpr reg)) := by
  have effect : (program initial.pc).evalInst instructions[i.val]! s = compared s reg (sitePC initial.pc j) := by
    rw [code]
    change (execInstWithSvc noSyscalls (.addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr reg) .LSL 0) s) = _
    simp only [execInstWithSvc, execAddSubShift, shiftVal, shift64,
      show (0 : Nat) % 64 = 0 from rfl, BitVec.shiftLeft_zero, State.readReg]
    change (s.setPState (AddWithCarry64 (s.readReg64 (.gpr 9))
      (~~~s.readReg64 (.gpr reg)) true).2).setPC (s.pc + 4#64) = _
    rw [c.pc, site_add _ i j _ next]
    rfl
  have obs : observe s instructions[i.val]! = event initial.pc i := by
    rw [code]
    exact congrArg (fun pc => (⟨pc, none, none⟩ : Access)) c.pc
  have frame : CoreFrame s (compared s reg (sitePC initial.pc j)) := core_flags s _ _
  exact ⟨c.instruction entry effect obs, ⟨rfl, c.live, c.mem, c.sp, c.frame.trans frame⟩,
    Discv5.IPLAN.ARM64.cmp64_eq _ _⟩

private theorem request_guard {initial s : State} (entry : Entry initial) {index count : Nat}
    (listed : index < slotCount) (ready : LoopState initial s 23 index count) :
    ∃ t, Replay initial.pc (returnPC initial) s [fieldEvent initial 23 index 104 8, event initial.pc 24, event initial.pc 25] t ∧
      LoopState initial t (if idWordMatches initial index then 26 else 39) index count := by
  let p := slotAddress (table initial) index + 104#64
  have allowed : s.mem.canRead p 8 = true := ready.cursor.mem.symm ▸ (table_spill_read entry listed (off := 104) (width := 8) (by decide))
  have address : s.readReg64 (.gpr 22) + 104#64 = p := by rw [ready.slot]
  obtain ⟨h23, c24⟩ := ready.cursor.loadWordAt (j := 24) entry 9 22 104 p (by decide) (by decide) address allowed rfl rfl
  let loaded := writeAt s 9 (s.mem.read64 p) (sitePC initial.pc 24)
  have words : loaded.readReg64 (.gpr 9) = (slotData initial index).requestId := by
    unfold loaded
    rw [write_same _ _ _ _ (by decide), ready.cursor.mem]
    exact table_word_same entry listed (off := 104) (by decide)
  have keep : LoopState initial loaded 24 index count := ready.transferWrite 9 (by decide) _ c24
  obtain ⟨h24, c25, zf⟩ := compareAt (j := 25) entry c24 20 rfl rfl
  let tested := compared loaded 20 (sitePC initial.pc 25)
  have test : tested.pstate.z = idWordMatches initial index := by
    change tested.pstate.z = _
    rw [zf, words, keep.requestId]
    rfl
  cases same : idWordMatches initial index
  · obtain ⟨h25, c39⟩ := c25.neAt (j := 39) entry 56 true rfl (congrArg Bool.not (test.trans same)) rfl
    exact ⟨_, h23.append (h24.append h25), keep.transfer c39 (fun _ _ _ => rfl)⟩
  · obtain ⟨h25, c26⟩ := c25.neAt (j := 26) entry 56 false rfl (congrArg Bool.not (test.trans same)) rfl
    exact ⟨_, h23.append (h24.append h25), keep.transfer c26 (fun _ _ _ => rfl)⟩

private theorem kind_guard {initial s : State} (entry : Entry initial) {index count : Nat}
    (listed : index < slotCount) (ready : LoopState initial s 20 index count) :
    ∃ t, Replay initial.pc (returnPC initial) s
      ([fieldEvent initial 20 index 125 1, event initial.pc 21, event initial.pc 22] ++
      if kindMatches initial index then [fieldEvent initial 23 index 104 8, event initial.pc 24, event initial.pc 25] else []) t ∧
      LoopState initial t (if kindMatches initial index && idWordMatches initial index then 26 else 39) index count := by
  let p := slotAddress (table initial) index + 125#64
  have allowed : s.mem.canRead p 1 = true := ready.cursor.mem.symm ▸ (table_spill_read entry listed (off := 125) (width := 1) (by decide))
  have address : s.readReg64 (.gpr 22) + 125#64 = p := by rw [ready.slot]
  obtain ⟨h20, c21⟩ := ready.cursor.loadByteAt (j := 21) entry 9 22 125 p (by decide) (by decide) address allowed rfl rfl
  let loaded := writeAt s 9 ((s.mem.read8 p).zeroExtend 64) (sitePC initial.pc 21)
  have bytes : loaded.readReg64 (.gpr 9) = (slotData initial index).kind.zeroExtend 64 := by
    unfold loaded
    rw [write_same _ _ _ _ (by decide), ready.cursor.mem]
    exact congrArg (BitVec.zeroExtend 64) (table_read8_same entry listed (off := 125) (by decide))
  have keep : LoopState initial loaded 21 index count := ready.transferWrite 9 (by decide) _ c21
  obtain ⟨h21, c22, zf⟩ := compareAt (j := 22) entry c21 21 rfl rfl
  let tested := compared loaded 21 (sitePC initial.pc 22)
  have test : tested.pstate.z = kindMatches initial index := by
    change tested.pstate.z = _
    rw [zf, bytes, keep.kind]
    rfl
  cases same : kindMatches initial index
  · obtain ⟨h22, c39⟩ := c22.neAt (j := 39) entry 68 true rfl (congrArg Bool.not (test.trans same)) rfl
    refine ⟨tested.setPC (sitePC initial.pc 39), ?_, keep.transfer c39 (fun _ _ _ => rfl)⟩
    simpa only [Bool.false_eq_true, if_false, List.append_nil] using h20.append (h21.append h22)
  · obtain ⟨h22, c23⟩ := c22.neAt (j := 23) entry 68 false rfl (congrArg Bool.not (test.trans same)) rfl
    obtain ⟨t, rid, checks⟩ := request_guard entry listed (keep.transfer c23 (fun _ _ _ => rfl))
    exact ⟨t, h20.append (h21.append (h22.append rid)), checks⟩

theorem guard_slots {initial s : State} (entry : Entry initial) {index count : Nat}
    (listed : index < slotCount) (ready : LoopState initial s 18 index count) :
    ∃ t, Replay initial.pc (returnPC initial) s (guardTrace initial index) t ∧
      LoopState initial t (if eligible initial index then 26 else 39) index count := by
  let p := slotAddress (table initial) index + 124#64
  let marker := (slotData initial index).marker
  have allowed : s.mem.canRead p 1 = true := ready.cursor.mem.symm ▸ (table_spill_read entry listed (off := 124) (width := 1) (by decide))
  have address : s.readReg64 (.gpr 22) + 124#64 = p := by rw [ready.slot]
  obtain ⟨h18, c19⟩ := ready.cursor.loadByteAt (j := 19) entry 9 22 124 p (by decide) (by decide) address allowed rfl rfl
  let loaded := writeAt s 9 ((s.mem.read8 p).zeroExtend 64) (sitePC initial.pc 19)
  have keep : LoopState initial loaded 19 index count := ready.transferWrite 9 (by decide) _ c19
  have bytes : loaded.readReg .W32 (.gpr 9) = marker.zeroExtend 64 := by
    change ((loaded.readReg64 (.gpr 9)).truncate 32).zeroExtend 64 = _
    unfold loaded
    rw [write_same _ _ _ _ (by decide), ready.cursor.mem,
      (show (spilled initial).read8 p = marker from table_read8_same entry listed (off := 124) (by decide))]
    simp
  by_cases free : marker = 0#8
  · have inactive : active initial index = false := by
      change (marker != 0#8) = false
      rw [free]
      rfl
    have test : (loaded.readReg .W32 (.gpr 9) == 0#64) = true := by rw [bytes, free]; rfl
    obtain ⟨h19, c39⟩ := c19.cbzAt (j := 39) entry .W32 9 80 true rfl test rfl
    refine ⟨loaded.setPC (sitePC initial.pc 39), ?_, ?_⟩
    · simpa only [guardTrace, inactive, Bool.false_eq_true, if_false, List.append_nil] using h18.append h19
    · simpa only [eligible, inactive, Bool.false_and, Bool.false_eq_true, if_false] using keep.transfer c39 (fun _ _ _ => rfl)
  · have existsSlot : active initial index = true := by
      change (marker != 0#8) = true
      simp [free]
    have test : (loaded.readReg .W32 (.gpr 9) == 0#64) = false := by
      rw [bytes]
      apply beq_eq_false_iff_ne.mpr
      intro eq
      exact free (by simpa using congrArg (BitVec.setWidth 8) eq)
    obtain ⟨h19, c20⟩ := c19.cbzAt (j := 20) entry .W32 9 80 false rfl test rfl
    obtain ⟨t, rest, checks⟩ := kind_guard entry listed (keep.transfer c20 (fun _ _ _ => rfl))
    refine ⟨t, ?_, ?_⟩
    · simpa only [guardTrace, existsSlot, if_pos rfl, List.append_assoc] using h18.append (h19.append rest)
    · simpa only [eligible, existsSlot, Bool.true_and] using checks

end Discv5.RequestMatch.ARM64
