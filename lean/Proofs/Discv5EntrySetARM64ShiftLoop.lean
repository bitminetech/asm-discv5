import Proofs.Discv5EntrySetARM64ShiftStep

namespace Discv5.EntrySet.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.MsgField.ARM64 (writeAt write_same write_other)
open Discv5.Model.Closer.ARM64 (compareFlags compare_carry compare_zero)

def currentShift (s : State) : Nat := (s.readReg64 (.gpr 26)).toNat
def insertionSlot (s : State) : Nat := (s.readReg64 (.gpr 24)).toNat

def shiftGate (base : Address) (s : State) : State :=
  (s.setPState (compareFlags (s.readReg64 (.gpr 26)) (s.readReg64 (.gpr 24)))).setPC
    (sitePC base (if currentShift s ≤ insertionSlot s then 55 else 46))

theorem shift_gate {initial s : State} (entry : Entry initial)
    (frame : DataFrame initial s.mem) (live : s.status = .Running)
    (pc : s.pc = sitePC initial.pc 44) :
    Replay initial.pc (continuation initial) s [marked initial 44, marked initial 45]
      (shiftGate initial.pc s) := by
  let mid := (s.setPState (compareFlags (s.readReg64 (.gpr 26)) (s.readReg64 (.gpr 24)))).setPC
    (sitePC initial.pc 45)
  have loaded := frame.caller_image entry
  have cmp := compare_at (i := 44) (next := 45) entry loaded live pc 26 24 rfl
    (site_add _ _ _ _ (by decide))
  have branch := retire_branch (u := mid) entry loaded live 45 55 46 rfl .LS 40 rfl
    (site_add _ _ _ _ (by decide)) (site_add _ _ _ _ (by decide))
  have condition : ConditionHolds .LS mid.pstate = decide (currentShift s ≤ insertionSlot s) := by
    change (!((compareFlags _ _).c && !(compareFlags _ _).z)) = _
    rw [compare_carry, compare_zero]
    have related : (s.readReg64 (.gpr 26) = s.readReg64 (.gpr 24)) ↔ currentShift s = insertionSlot s :=
      BitVec.toNat_inj.symm
    simp only [related, currentShift, insertionSlot]
    have ordered (x y : Nat) : (!(decide (y ≤ x) && !decide (x = y))) = decide (x ≤ y) := by
      by_cases same : x = y
      · subst y
        simp
      · by_cases lower : x ≤ y
        · have opposite : ¬ y ≤ x := by omega
          simp [opposite, lower]
        · have opposite : y ≤ x := by omega
          simp [same, opposite, lower]
    exact ordered _ _
  rw [condition] at branch
  simpa only [shiftGate, decide_eq_true_eq] using cmp.append branch

def shiftDown (base : Address) (s : State) : State :=
  writeAt s 26 (s.readReg64 (.gpr 26) - 1) (sitePC base 44)

theorem shift_down {initial s : State} (entry : Entry initial)
    (frame : DataFrame initial s.mem) (live : s.status = .Running)
    (pc : s.pc = sitePC initial.pc 53) :
    Replay initial.pc (continuation initial) s [marked initial 53, marked initial 54]
      (shiftDown initial.pc s) := by
  let v := writeAt s 26 (s.readReg64 (.gpr 26) - 1) (sitePC initial.pc 54)
  have dec := sub_immediate_at (i := 53) (next := 54) entry (frame.caller_image entry) live pc 26 26 1 rfl
    (site_add _ _ _ _ (by decide))
  have jump := jump_at (s := v) (i := 54) (next := 44) entry (frame.caller_image entry) live rfl (-40) rfl
    (site_add _ _ _ _ (by decide))
  exact dec.append jump

structure ShiftReady (initial s : State) (n stop : Nat) : Prop where
  here : s.pc = sitePC initial.pc 44
  state : s.readReg64 (.gpr 19) = stateAddress initial
  current : s.readReg64 (.gpr 26) = BitVec.ofNat 64 n
  part : s.readReg64 (.gpr 24) = BitVec.ofNat 64 stop
  frame : DataFrame initial s.mem
  live : s.status = .Running
  aligned : s.sp.toNat % 16 = 0

def shiftRetirement (s : State) (top : Nat) : Nat → List Event
  | 0 => [marked s 44, marked s 45]
  | k + 1 =>
    ([44,45,46,47,48,49,50,51,52].map (marked s)) ++
    (Discv5.Copy.ARM64.callTrace (copyPC s.pc) (slotRegion s top 0 slotSize).base
      (slotRegion s (top - 1) 0 slotSize).base slotSize).map Event.copy ++
    [marked s 53, marked s 54] ++ shiftRetirement s (top - 1) k

theorem shift_loop {initial : State} (copy : CheckedCopy) (entry : Entry initial)
    (stop k : Nat) {s : State} (fit : stop + k < capacity)
    (ready : ShiftReady initial s (stop + k) stop) :
    ∃ t events, Replay initial.pc (continuation initial) s events t ∧
      t.pc = sitePC initial.pc 55 ∧ t.status = .Running ∧
      t.mem = shiftTail initial (stop + k) k s.mem ∧ DataFrame initial t.mem ∧ t.sp = s.sp ∧
      events = shiftRetirement initial (stop + k) k ∧
      (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 25 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) := by
  induction k generalizing s with
  | zero =>
    have done : currentShift s ≤ insertionSlot s := by
      unfold currentShift insertionSlot
      rw [ready.current, ready.part, Nat.add_zero]
      exact Nat.le_refl _
    have run := shift_gate entry ready.frame ready.live ready.here
    refine ⟨shiftGate initial.pc s, _, run, ?_, ready.live, rfl, ready.frame, rfl, rfl, fun _ _ _ => rfl⟩
    change sitePC initial.pc (if currentShift s ≤ insertionSlot s then 55 else 46) = _
    rw [if_pos done]
  | succ k ih =>
    let j := stop + (k + 1)
    have jFit : j < capacity := fit
    have jPos : 0 < j := by unfold j; omega
    have jSmall : j < 2^64 := by change j < 16 at jFit; omega
    have stopSmall : stop < 2^64 := by unfold j at jSmall; omega
    have cont : ¬ currentShift s ≤ insertionSlot s := by
      unfold currentShift insertionSlot
      rw [ready.current, ready.part, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt jSmall, Nat.mod_eq_of_lt stopSmall]
      omega
    let u := shiftGate initial.pc s
    have prefixRun := shift_gate entry ready.frame ready.live ready.here
    have here : u.pc = sitePC initial.pc 46 := by
      change sitePC initial.pc (if currentShift s ≤ insertionSlot s then 55 else 46) = _
      rw [if_neg cont]
    obtain ⟨v, copied, transfer, returned, vLive, copiedMem, vFrame, vSP, copiedTrace, registers⟩ :=
      shift_transfer (s := u) copy entry ready.frame ready.live ready.aligned here jPos jFit ready.state ready.current
    let w := shiftDown initial.pc v
    have down := shift_down entry vFrame vLive returned
    have dec : BitVec.ofNat 64 j - 1#64 = BitVec.ofNat 64 (stop + k) := by
      rw [show j = (stop + k) + 1 by unfold j; omega, BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    have wCurrent : w.readReg64 (.gpr 26) = BitVec.ofNat 64 (stop + k) := by
      unfold w shiftDown
      rw [write_same _ _ _ _ (by decide)]
      rw [(registers 26 (by decide) (by decide)).trans ready.current]
      exact dec
    have wState : w.readReg64 (.gpr 19) = stateAddress initial := by
      unfold w shiftDown
      rw [write_other _ _ _ _ _ (by decide)]
      exact (registers 19 (by decide) (by decide)).trans ready.state
    have wPart : w.readReg64 (.gpr 24) = BitVec.ofNat 64 stop := by
      unfold w shiftDown
      rw [write_other _ _ _ _ _ (by decide)]
      exact (registers 24 (by decide) (by decide)).trans ready.part
    have vAligned : v.sp.toNat % 16 = 0 := by
      rw [vSP]
      exact ready.aligned
    have next : ShiftReady initial w (stop + k) stop := ⟨rfl, wState, wCurrent, wPart, vFrame, vLive, vAligned⟩
    obtain ⟨t, trace, tail, finalPC, finalLive, finalMem, finalFrame, finalSP, finalTrace, finalRegs⟩ :=
      ih (by omega) next
    have final : t.mem = shiftTail initial j (k + 1) s.mem := by
      rw [finalMem]
      change shiftTail initial (stop + k) k v.mem = _
      rw [copiedMem, shiftTail, show j - 1 = stop + k by unfold j; omega]
      rfl
    refine ⟨t, _, prefixRun.append (transfer.append (down.append tail)), finalPC, finalLive,
      final, finalFrame, finalSP.trans vSP, ?_, ?_⟩
    · rw [copiedTrace, finalTrace, shiftRetirement, show j - 1 = stop + k by unfold j; omega]
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_assoc]
      rfl
    · intro r lo hi
      have diff : r ≠ 26#5 := by intro eq; subst r; contradiction
      exact (finalRegs r lo hi).trans ((write_other _ _ _ _ _ diff).trans (registers r lo (by omega)))

end Discv5.EntrySet.ARM64
