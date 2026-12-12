import ImportedProofs.Discv5PacketDecode.ARM64.AuthLength

namespace Discv5.PacketDecode.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.Poly1305.ARM64 (decodeAt)

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

def envelopeFailure (flag remaining count : Addr) : Prop :=
  (flag ≠ 1#64 ∧ remaining.toNat < 48) ∨ remaining.toNat < count.toNat ∨ 473 < count.toNat

instance (flag remaining count : Addr) : Decidable (envelopeFailure flag remaining count) :=
  inferInstanceAs (Decidable ((flag ≠ 1#64 ∧ remaining.toNat < 48) ∨ remaining.toNat < count.toNat ∨ 473 < count.toNat))

structure GuardFrame (s t : State) : Prop where
  regs : t.regs = s.regs
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  live : t.status = s.status

theorem GuardFrame.reg {s t : State} (h : GuardFrame s t) (r : Reg) (off : r ≠ .sp) :
    t.readReg64 r = s.readReg64 r := by
  cases r <;> simp_all [State.readReg64, RegFile.read, h.regs]

theorem GuardFrame.trans {a b c : State} (h : GuardFrame a b) (j : GuardFrame b c) : GuardFrame a c :=
  ⟨j.regs.trans h.regs, j.memory.trans h.memory, j.stack.trans h.stack, j.live.trans h.live⟩

theorem compare_exit_frame (s : State) (a b target next : Addr) (ok : Prop) [Decidable ok] :
    GuardFrame s (compareExit s a b target next ok) := ⟨rfl, rfl, rfl, rfl⟩

def extentCheckTrace (base sp flag remaining : Addr) : List InstructionObservation :=
  if flag = 1#64 then [] else
    comparisonTrace (base + 288#64) sp (if remaining.toNat < 48 then base + 612#64 else base + 296#64)

def envelopeGuardTrace (base sp flag remaining count : Addr) : List InstructionObservation :=
  comparisonTrace (base + 280#64) sp (if flag = 1#64 then base + 296#64 else base + 288#64) ++
  extentCheckTrace base sp flag remaining ++
  (if flag ≠ 1#64 ∧ remaining.toNat < 48 then [] else
    comparisonTrace (base + 296#64) sp (if remaining.toNat < count.toNat then base + 612#64 else base + 304#64)) ++
  (if (flag ≠ 1#64 ∧ remaining.toNat < 48) ∨ remaining.toNat < count.toNat then [] else
    comparisonTrace (base + 304#64) sp (if 473 < count.toNat then base + 612#64 else base + 312#64))

theorem auth_guards_linked {base copy ctr loadBE : Addr} {calls : CallWords} {s : State}
    (pc : s.pc = base + 280#64) (loaded : (program base calls).CodeLoaded s.mem)
    (live : s.status = .Running) :
    ∃ t events, LinkedExecution (imageAt base copy ctr loadBE calls) s events t ∧
      events.length ≤ 8 ∧ GuardFrame s t ∧
      t.pc = (if envelopeFailure (s.readReg64 .x25) (s.readReg64 .x9) (s.readReg64 .x26)
        then base + 612#64 else base + 312#64) ∧ events =
        envelopeGuardTrace base s.sp (s.readReg64 .x25) (s.readReg64 .x9) (s.readReg64 .x26) := by
  let flag := s.readReg64 .x25
  let remaining := s.readReg64 .x9
  let n := s.readReg64 .x26
  let t := compareExit s flag 1#64 (base + 296#64) (base + 288#64) (flag = 1#64)
  obtain ⟨first, start, cost, firstTrace⟩ := compare_linked (copy := copy) (ctr := ctr) (loadBE := loadBE)
    (atCmp := 280) (atBranch := 284) (delta := 12#64)
    (cmp := cmpImmediate .x25 1) (cond := .EQ) pc (by decide) rfl loaded live
    (by rfl) (by rfl) (by rfl) (by rfl) (show _ = compareLength s flag 1#64 by rfl) (by rfl) (comparison_eq flag 1#64)
  have initial : LinkedExecution (imageAt base copy ctr loadBE calls) s first t := by
    simpa only [BitVec.add_assoc, show 284#64 + 12#64 = 296#64 by decide] using start
  have tFrame : GuardFrame s t := compare_exit_frame _ _ _ _ _ _
  have tPc : t.pc = if flag = 1#64 then base + 296#64 else base + 288#64 := rfl
  have firstExact : first =
      comparisonTrace (base + 280#64) s.sp (if flag = 1#64 then base + 296#64 else base + 288#64) := by
    rw [firstTrace, pc, BitVec.add_assoc]
    rfl
  let fail := (flag ≠ 1#64 ∧ remaining.toNat < 48)
  have branch :
      (∃ u mid, LinkedExecution (imageAt base copy ctr loadBE calls) t mid u ∧ mid.length ≤ 2 ∧
        GuardFrame s u ∧ u.pc = (if fail then base + 612#64 else base + 296#64) ∧
        mid = extentCheckTrace base s.sp flag remaining) := by
    by_cases one : flag = 1#64
    · exact ⟨t, [], .nil t live, by decide, tFrame, by simp [tPc, one, fail], by simp [extentCheckTrace, one]⟩
    · let u := compareExit t remaining 48#64 (base + 612#64) (base + 296#64) (remaining.toNat < 48)
      have before : t.pc = base + 288#64 := by rw [tPc, if_neg one]
      obtain ⟨mid, ran, budget, midTrace⟩ := compare_linked (copy := copy) (ctr := ctr) (loadBE := loadBE)
        (atCmp := 288) (atBranch := 292) (delta := 320#64) (cmp := cmpImmediate .x9 48) (cond := .CC)
        before (by decide) rfl (initial.keeps_code loaded) (show t.status = .Running from live)
        (by rfl) (by rfl) (by rfl) (by rfl)
        (show _ = compareLength t remaining 48#64 by rfl) (by rfl) (comparison_lo remaining 48#64)
      have midRun : LinkedExecution (imageAt base copy ctr loadBE calls) t mid u := by
        simpa only [BitVec.add_assoc, show 292#64 + 320#64 = 612#64 by decide] using ran
      have uFrame := tFrame.trans (compare_exit_frame t remaining 48#64 (base + 612#64) (base + 296#64)
        (remaining.toNat < 48))
      refine ⟨u, mid, midRun, by omega, uFrame, ?_, ?_⟩
      · change (if remaining.toNat < 48 then base + 612#64 else base + 296#64) = _
        simp [fail, one]
      · rw [midTrace, before, tFrame.stack, extentCheckTrace, if_neg one, BitVec.add_assoc]
        rfl
  obtain ⟨u, mid, midRun, midCost, uFrame, uPc, midExact⟩ := branch
  have beforeChecks := initial.append midRun
  by_cases failed : fail
  · dsimp only [fail] at failed
    refine ⟨u, _, beforeChecks, ?_, uFrame, ?_, ?_⟩
    · rw [List.length_append, cost]; omega
    · rw [uPc, if_pos failed, if_pos (show envelopeFailure flag remaining n from Or.inl failed)]
    · change first ++ mid = envelopeGuardTrace base s.sp flag remaining n
      unfold envelopeGuardTrace
      rw [if_pos failed, if_pos (Or.inl failed), List.append_nil, List.append_nil, firstExact, midExact]
  · dsimp only [fail] at failed
    rw [if_neg failed] at uPc
    let v := compareExit u n remaining (base + 612#64) (base + 304#64) (remaining.toNat < n.toNat)
    obtain ⟨second, fitRun, fitCost, fitTrace⟩ := compare_linked (copy := copy) (ctr := ctr) (loadBE := loadBE)
      (atCmp := 296) (atBranch := 300) (delta := 312#64) (cmp := cmpRegister .x26 .x9) (cond := .HI)
      uPc (by decide) rfl (beforeChecks.keeps_code loaded) (uFrame.live.trans live) (by rfl) (by rfl) (by rfl)
      (by rfl) (by rw [cmp_reg_effect, uFrame.reg .x26 (by decide), uFrame.reg .x9 (by decide)])
      (by rfl) (comparison_hi n remaining)
    have fitSteps : LinkedExecution (imageAt base copy ctr loadBE calls) u second v := by
      simpa only [BitVec.add_assoc, show 300#64 + 312#64 = 612#64 by decide] using fitRun
    have vFrame := uFrame.trans (compare_exit_frame u n remaining (base + 612#64) (base + 304#64)
      (remaining.toNat < n.toNat))
    have vPc : v.pc = if remaining.toNat < n.toNat then base + 612#64 else base + 304#64 := rfl
    have fitExact : second =
        comparisonTrace (base + 296#64) s.sp
          (if remaining.toNat < n.toNat then base + 612#64 else base + 304#64) := by
      rw [fitTrace, uPc, uFrame.stack, BitVec.add_assoc]
      rfl
    have throughFit := beforeChecks.append fitSteps
    by_cases tooLong : remaining.toNat < n.toNat
    · refine ⟨v, _, throughFit, ?_, vFrame, ?_, ?_⟩
      · simp only [List.length_append, cost, fitCost]; omega
      · rw [vPc, if_pos tooLong, if_pos (show envelopeFailure flag remaining n from Or.inr (Or.inl tooLong))]
      · change (first ++ mid) ++ second = envelopeGuardTrace base s.sp flag remaining n
        simp only [envelopeGuardTrace, failed, tooLong, ↓reduceIte, or_true, List.append_nil, firstExact, midExact, fitExact]
    · rw [if_neg tooLong] at vPc
      let w := compareExit v n 473#64 (base + 612#64) (base + 312#64) (473 < n.toNat)
      obtain ⟨last, capped, capCost, capTrace⟩ := compare_linked (copy := copy) (ctr := ctr) (loadBE := loadBE)
        (atCmp := 304) (atBranch := 308) (delta := 304#64) (cmp := cmpImmediate .x26 473) (cond := .HI)
        vPc (by decide) rfl (throughFit.keeps_code loaded) (vFrame.live.trans live)
        (by rfl) (by rfl) (by rfl) (by rfl)
        (by change compareLength v (v.readReg64 .x26) 473#64 = compareLength v (s.readReg64 .x26) 473#64; rw [vFrame.reg .x26 (by decide)]) (by rfl) (comparison_hi n 473#64)
      have capRun : LinkedExecution (imageAt base copy ctr loadBE calls) v last w := by
        simpa only [BitVec.add_assoc, show 308#64 + 304#64 = 612#64 by decide] using capped
      refine ⟨w, _, throughFit.append capRun, ?_, vFrame.trans (compare_exit_frame _ _ _ _ _ _), ?_, ?_⟩
      · simp only [List.length_append, cost, fitCost, capCost]; omega
      · change (if 473 < n.toNat then base + 612#64 else base + 312#64) = _
        have noShort : ¬ (s.readReg64 .x25 ≠ 1#64 ∧ (s.readReg64 .x9).toNat < 48) := failed
        simp [envelopeFailure, noShort, tooLong, remaining, n]
      · have capExact : last =
            comparisonTrace (base + 304#64) s.sp
              (if 473 < n.toNat then base + 612#64 else base + 312#64) := by
          rw [capTrace, vPc, vFrame.stack, BitVec.add_assoc]
          rfl
        change ((first ++ mid) ++ second) ++ last = envelopeGuardTrace base s.sp flag remaining n
        simp only [envelopeGuardTrace, failed, tooLong, ↓reduceIte, or_false, firstExact, midExact, fitExact, capExact]

end Discv5.PacketDecode.ARM64
