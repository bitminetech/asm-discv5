import Proofs.Discv5ChallengeFindARM64Control

namespace Discv5.ChallengeFind.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt write_same write_other)
open Discv5.Model.Closer.ARM64 (compareFlags)

set_option maxRecDepth 4096
set_option maxHeartbeats 1100000

def sentEvent (s : State) (site : Site) (i : Nat) : Access :=
  ⟨sitePC s.pc site, some (sentAddress s i, 8), none⟩

def expiryTrace (s : State) (i : Nat) : List Access :=
  [sentEvent s 21 i, event s.pc 22] ++
    if (slotData s i).sent = 0#64 then []
    else [event s.pc 23, event s.pc 24, event s.pc 25] ++
      if expired (clock s) (slotData s i) then [clearEvent s i, event s.pc 27] else []

def usable (s : State) (i : Nat) : Bool :=
  ((slotData s i).sent != 0#64) && !(expired (clock s) (slotData s i))

def sentAfter (s : State) (m : Memory) (i : Nat) : Memory :=
  if expired (clock s) (slotData s i) then clearSent s m i else m

theorem expiry {initial s : State} (entry : Entry initial) {i count : Nat}
    (listed : i < slotCount) (ready : LoopState initial s 21 i count)
    (untouched : s.mem.read64 (sentAddress initial i) = (slotData initial i).sent) :
    ∃ t, Replay initial.pc (returnPC initial) s (expiryTrace initial i) t ∧
      LoopState initial t (if usable initial i then 28 else 48) i count ∧
      t.readReg64 (.gpr 24) = s.readReg64 (.gpr 24) ∧ t.mem = sentAfter initial s.mem i := by
  let stamp := (slotData initial i).sent
  let addr := sentAddress initial i
  have address : s.readReg64 (.gpr 22) + 64#64 = addr := by rw [ready.slot]; rfl
  let a := writeAt s 9 (s.mem.read64 addr) (sitePC initial.pc 22)
  obtain ⟨loaded, c22⟩ := ready.cursor.loadWordAt (j := 22) entry 9 22 64 addr
    (by decide) (by decide) address (ready.cursor.mem.sentReadable entry listed) rfl rfl
  have word : a.readReg64 (.gpr 9) = stamp := (write_same _ _ _ _ (by decide)).trans untouched
  have same (r : BitVec 5) (h : r ≠ 9#5) : a.readReg64 (.gpr r) = s.readReg64 (.gpr r) :=
    write_other _ _ _ _ _ h
  have state := ready.scratch _ (by decide) c22
  by_cases free : stamp = 0#64
  · have test : (a.readReg .W64 (.gpr 9) == 0#64) = true := by
      change (a.readReg64 (.gpr 9) == 0#64) = _
      rw [word, free]
      rfl
    obtain ⟨branch, c48⟩ := c22.cbzAt (j := 48) entry .W64 9 104 true rfl test rfl
    have notExpired : expired (clock initial) (slotData initial i) = false := by
      unfold expired
      change (stamp != 0#64 && _) = _
      rw [free]
      rfl
    refine ⟨a.setPC (sitePC initial.pc 48), ?_, ?_, same 24 (by decide), ?_⟩
    · simpa only [expiryTrace, show (slotData initial i).sent = stamp from rfl, free,
        if_pos rfl, List.append_nil, sentEvent, addr, event] using loaded.append branch
    · simpa [usable, show (slotData initial i).sent = stamp from rfl, free] using state.pc c48
    · change s.mem = sentAfter initial s.mem i
      simp [sentAfter, notExpired]
  · have test : (a.readReg .W64 (.gpr 9) == 0#64) = false := by
      change (a.readReg64 (.gpr 9) == 0#64) = _
      rw [word]
      exact beq_eq_false_iff_ne.mpr free
    obtain ⟨branch, c23⟩ := c22.cbzAt (j := 23) entry .W64 9 104 false rfl test rfl
    let b := a.setPC (sitePC initial.pc 23)
    let c := writeAt b 10 (b.readReg64 (.gpr 9) + 1000#64) (sitePC initial.pc 24)
    obtain ⟨plus, c24⟩ := c23.addAt (j := 24) entry 10 9 1000 (by decide) (by decide) rfl rfl
    obtain ⟨cmp, c25⟩ := c24.compareAt (j := 25) entry (.gpr 10) (.gpr 25) rfl rfl
    let flags := (c.setPState (compareFlags (c.readReg64 (.gpr 10)) (c.readReg64 (.gpr 25)))).setPC
      (sitePC initial.pc 25)
    have word1000 : c.readReg64 (.gpr 10) = stamp + timeout := by
      unfold c b
      rw [write_same _ _ _ _ (by decide)]
      change a.readReg64 (.gpr 9) + 1000#64 = _
      rw [word]
      rfl
    have prepared := (state.pc c23).scratch _ (by decide) c24
    have hi : ConditionHolds .HI flags.pstate = usable initial i := by
      change ConditionHolds .HI (compareFlags (c.readReg64 (.gpr 10)) (c.readReg64 (.gpr 25))) = _
      have knownClock : c.readReg64 (.gpr 25) = clock initial + 1#64 := prepared.clock
      rw [compare_hi, word1000, knownClock]
      unfold usable expired
      change decide ((clock initial + 1#64).toNat < (stamp + timeout).toNat) =
        (stamp != 0#64 && !(stamp != 0#64 && !decide ((clock initial + 1#64).toNat < (stamp + timeout).toNat)))
      have used : (stamp != 0#64) = true := by rw [bne, beq_eq_false_iff_ne.mpr free]; rfl
      rw [used]
      cases decide ((clock initial + 1#64).toNat < (stamp + timeout).toNat) <;> rfl
    have loop : LoopState initial flags 25 i count := prepared.transfer c25 (fun _ _ _ => rfl)
    have reserve : flags.readReg64 (.gpr 24) = s.readReg64 (.gpr 24) :=
      (write_other b 10 24 (b.readReg64 (.gpr 9) + 1000#64) (sitePC initial.pc 24) (by decide)).trans (same 24 (by decide))
    have before := loaded.append (branch.append (plus.append cmp))
    cases timeoutHit : expired (clock initial) (slotData initial i)
    · have yes : usable initial i = true := by simp [usable, timeoutHit, show (slotData initial i).sent = stamp from rfl, free]
      obtain ⟨jmp, c28⟩ := c25.condAt (j := 28) entry .HI 12 true rfl (hi.trans yes) rfl
      refine ⟨flags.setPC (sitePC initial.pc 28), ?_, ?_, reserve, ?_⟩
      · simpa only [expiryTrace, show (slotData initial i).sent = stamp from rfl, if_neg free,
          timeoutHit, Bool.false_eq_true, if_false, List.append_nil, List.append_assoc, sentEvent, addr, event]
          using before.append jmp
      · simpa only [yes, Bool.true_eq, if_true] using loop.pc c28
      · change s.mem = sentAfter initial s.mem i
        simp [sentAfter, timeoutHit]
    · have no : usable initial i = false := by simp [usable, timeoutHit]
      obtain ⟨branch, c26⟩ := c25.condAt (j := 26) entry .HI 12 false rfl (hi.trans no) rfl
      have atStore := loop.pc c26
      obtain ⟨stored, c27, storedMem⟩ := c26.clearAt entry listed atStore.slot
      obtain ⟨jmp, c48⟩ := c27.jumpAt (j := 48) entry 84 rfl rfl
      let afterClear := ((flags.setPC (sitePC initial.pc 26)).setMem (clearSent initial s.mem i)).setPC (sitePC initial.pc 27)
      refine ⟨afterClear.setPC (sitePC initial.pc 48), ?_, ?_, reserve, ?_⟩
      · simpa only [expiryTrace, show (slotData initial i).sent = stamp from rfl, if_neg free,
          timeoutHit, Bool.true_eq, if_true, List.append_assoc, sentEvent, addr, event]
          using before.append (branch.append (stored.append jmp))
      · simp only [no, Bool.false_eq_true, if_false]
        exact atStore.transfer c48 (fun _ _ _ => rfl)
      · simpa only [sentAfter, timeoutHit, Bool.true_eq, if_true] using storedMem

end Discv5.ChallengeFind.ARM64
