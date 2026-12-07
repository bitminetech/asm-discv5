import Proofs.Discv5ShellClockRISCV64LinuxBranch
import Proofs.Discv5ShellClockRISCV64LinuxTrace
import Proofs.Discv5ShellClockRISCV64LinuxRandomBytes

namespace Discv5.ShellClock.RISCV64.Linux

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ENREndpoint.RISCV64 (writeRAM)
open Discv5.ShellNow.LinuxRISCV64 (ClockCompletion)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2500000

def registerStep (base : Address) (i j : Slot) (reg : GPR) (value : Address) (s : Machine) : Machine :=
  put (reg.write (put s .nextPC (straight base i)) value) .PC (sitePC base j)

theorem read_registerStep (base : Address) (i j : Slot) (reg r : GPR) (d : Address) (s : Machine)
    (diff : reg ≠ r) : r.read (registerStep base i j reg d s) = r.read s := by
  simp only [registerStep, GPR.read_PC, GPR.read_other _ _ _ _ diff, GPR.read_nextPC]

theorem read_registerStep_own (base : Address) (i j : Slot) (reg : GPR) (d : Address) (s : Machine)
    (regular : reg ≠ .zero) : reg.read (registerStep base i j reg d s) = some d := by
  simp only [registerStep, GPR.read_PC, GPR.read_own _ _ _ regular]

def bodyMemory (place : Placement) (out now : Address) (reply : RandomReply) (s : Machine) :
    Std.ExtHashMap Nat (BitVec 8) :=
  if now = 0#64 then s.mem
  else randomWrites place (entropy out).base reply (writeRAM s (place.backing out) 8 now).mem

def resultStatus (now : Address) (random : RandomReply) : Address :=
  if now ≠ 0#64 ∧ random.full then 0#64 else 8#64

theorem branchClockTarget (base : Address) :
    sitePC base 11 + (32#13).signExtend 64 = sitePC base 21 := by
  change base + 24#64 + 32#64 = base + 56#64
  rw [BitVec.add_assoc]
  rfl

theorem branchRandomTarget (base : Address) :
    sitePC base 19 + (6#13).signExtend 64 = sitePC base 21 := by
  change base + 50#64 + 6#64 = base + 56#64
  rw [BitVec.add_assoc]
  rfl

def bodyTrace (base stack out now : Address) (random : RandomReply) : List Observation :=
  let event := publicEvent base stack out
  event 11 :: if now = 0#64 then []
  else [event 12, event 13, event 14, event 15, event 16, .user (observeRandom base out random),
    event 18, event 19] ++ (if random.full then [event 20] else [])

theorem run_body {p : Placement} {initial s : Machine} (e : Entry p initial)
    (clock : ClockCompletion) (random : RandomReply)
    (live : Stable p (pc initial) initial s)
    (here : s.regs.get? .PC = some (sitePC (pc initial) 11))
    (time : s.regs.get? .x10 = some (Discv5.ShellNow.reference clock.reply))
    (output : s.regs.get? .x9 = some (destination initial))
    (osError : s.regs.get? .x18 = some 8#64)
    (stack : s.regs.get? .x2 = some (frame (sp initial)).base) :
    ∃ t trace, Stable p (pc initial) initial t ∧ t.regs.get? .PC = some (sitePC (pc initial) 21) ∧
      t.regs.get? .x18 = some (resultStatus (Discv5.ShellNow.reference clock.reply) random) ∧
      t.regs.get? .x2 = some (frame (sp initial)).base ∧
      t.mem = bodyMemory p (destination initial) (Discv5.ShellNow.reference clock.reply) random s ∧
      trace = bodyTrace (pc initial) (sp initial) (destination initial) (Discv5.ShellNow.reference clock.reply) random ∧
      Replay p clock random (pc initial) (destination initial) (link initial) s trace t := by
  let base := pc initial
  let out := destination initial
  let now := Discv5.ShellNow.reference clock.reply
  have choice := branch_at e clock random 11 21 12 (by decide) live here
    .a0 .zero now 0 time rfl true 32 rfl (branchClockTarget base) (straight_to _ _ _ rfl)
  dsimp only at choice
  by_cases unusable : now = 0#64
  · have yes : ((now == (0 : Address)) == true) = true := by simp [unusable]
    rw [yes] at choice
    simp only [↓reduceIte] at choice
    obtain ⟨stable, target, mem, regs, issued⟩ := choice
    have status : GPR.s2.read (branchState base 11 21 true s) = some 8#64 := (regs .s2).trans osError
    have rstack : GPR.stack.read (branchState base 11 21 true s) = some (frame (sp initial)).base :=
      (regs .stack).trans stack
    refine ⟨_, _, stable, target, ?_, rstack, ?_, ?_, issued⟩
    · change GPR.s2.read (branchState base 11 21 true s) = some (resultStatus now random)
      simpa only [resultStatus, unusable, not_true_eq_false, false_and, if_false] using status
    · change (branchState base 11 21 true s).mem = bodyMemory p out now random s
      simpa only [bodyMemory, unusable, if_pos rfl] using mem
    · change [_] = bodyTrace base (sp initial) out now random
      rw [bodyTrace, if_pos unusable]
      rfl
  have no : ((now == (0 : Address)) == true) = false := by simp [unusable]
  rw [no] at choice
  simp only [Bool.false_eq_true, ↓reduceIte] at choice
  obtain ⟨at12, pc12, mem12, regs12, step11⟩ := choice
  let s12 := branchState base 11 12 false s
  have now12 : GPR.a0.read s12 = some now := (regs12 .a0).trans time
  have out12 : GPR.s1.read s12 = some out := (regs12 .s1).trans output
  have tickLoan : Span (tick out) (out + (0 : BitVec 12).signExtend 64) 8 := by
    simpa using firstTickWord e
  have alignTick : (out + (0 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    simpa using e.outputAlignment
  obtain ⟨at13, pc13, step12⟩ := store_at e clock random 12 13 (by decide) at12 pc12
    (straight_to _ _ _ rfl) .a0 .s1 now out 0 rfl
    ((GPR.read_nextPC s12 .a0 _).trans now12) ((GPR.read_nextPC s12 .s1 _).trans out12)
    (Or.inr tickLoan) alignTick
  let s13 := put (writeRAM (put s12 .nextPC (straight base 12)) (p.backing (out + (0 : BitVec 12).signExtend 64)) 8 now)
    .PC (sitePC base 13)
  have stack13 : GPR.stack.read s13 = some (frame (sp initial)).base := by
    rw [GPR.read_PC]
    exact (GPR.read_nextPC s12 .stack _).trans ((regs12 .stack).trans stack)
  have status13 : GPR.s2.read s13 = some 8#64 := by
    rw [GPR.read_PC]
    exact (GPR.read_nextPC s12 .s2 _).trans ((regs12 .s2).trans osError)
  have out13 : GPR.s1.read s13 = some out := by
    rw [GPR.read_PC]
    exact (GPR.read_nextPC s12 .s1 _).trans out12
  let buffer := (entropy out).base
  obtain ⟨at14, pc14, mem14, step13⟩ := reg_at e clock random 13 14 (by decide) at13 pc13
    (straight_to _ _ _ rfl) .a0 buffer
    (run_add _ .a0 .s1 out 8 ((GPR.read_nextPC s13 .s1 _).trans out13))
  let s14 := registerStep base 13 14 .a0 buffer s13
  obtain ⟨at15, pc15, mem15, step14⟩ := reg_at e clock random 14 15 (by decide) at14 pc14
    (straight_to _ _ _ rfl) .a1 32#64 (run_add _ .a1 .zero 0 32 rfl)
  let s15 := registerStep base 14 15 .a1 32#64 s14
  obtain ⟨at16, pc16, mem16, step15⟩ := reg_at e clock random 15 16 (by decide) at15 pc15
    (straight_to _ _ _ rfl) .a2 0#64 (run_add _ .a2 .zero 0 0 rfl)
  let s16 := registerStep base 15 16 .a2 0#64 s15
  obtain ⟨at17, pc17, mem17, step16⟩ := reg_at e clock random 16 17 (by decide) at16 pc16
    (straight_to _ _ _ rfl) .a7 278#64 (run_add _ .a7 .zero 0 278 rfl)
  let s17 := registerStep base 16 17 .a7 278#64 s16
  have reg17 (r : GPR) (h0 : .a0 ≠ r) (h1 : .a1 ≠ r) (h2 : .a2 ≠ r) (h7 : .a7 ≠ r) :
      r.read s17 = r.read s13 := by
    unfold s17 s16 s15 s14
    simp only [read_registerStep _ _ _ _ _ _ _ h0, read_registerStep _ _ _ _ _ _ _ h1,
      read_registerStep _ _ _ _ _ _ _ h2, read_registerStep _ _ _ _ _ _ _ h7]
  have arg0 : GPR.a0.read s17 = some buffer := by
    unfold s17 s16 s15 s14
    rw [read_registerStep _ _ _ _ _ _ _ (by decide : GPR.a7 ≠ .a0),
      read_registerStep _ _ _ _ _ _ _ (by decide : GPR.a2 ≠ .a0),
      read_registerStep _ _ _ _ _ _ _ (by decide : GPR.a1 ≠ .a0), read_registerStep_own _ _ _ _ _ _ (by decide)]
  have arg1 : GPR.a1.read s17 = some 32#64 := by
    unfold s17 s16 s15
    rw [read_registerStep _ _ _ _ _ _ _ (by decide : GPR.a7 ≠ .a1),
      read_registerStep _ _ _ _ _ _ _ (by decide : GPR.a2 ≠ .a1), read_registerStep_own _ _ _ _ _ _ (by decide)]
  have arg2 : GPR.a2.read s17 = some 0#64 := by
    unfold s17 s16
    rw [read_registerStep _ _ _ _ _ _ _ (by decide : GPR.a7 ≠ .a2), read_registerStep_own _ _ _ _ _ _ (by decide)]
  have arg7 : GPR.a7.read s17 = some 278#64 := read_registerStep_own _ _ _ _ _ _ (by decide)
  obtain ⟨at18, pc18, status18, step17⟩ :=
    random_raw_at e at17 pc17 arg7 arg0 arg1 arg2 clock random
  let s18 := completeRandom p buffer (sitePC base 18) random (put s17 .nextPC (straight base 17))
  have preserved18 (r : GPR) (different : GPR.a0 ≠ r) : r.read s18 = r.read s17 := by
    unfold s18 completeRandom
    change r.read (put (put (GPR.a0.write _ _) .nextPC _) .PC _) = r.read s17
    rw [GPR.read_PC, GPR.read_nextPC, GPR.read_other _ _ _ _ different]
    exact GPR.read_nextPC s17 r _
  obtain ⟨at19, pc19, mem19, step18⟩ := reg_at e clock random 18 19 (by decide) at18 pc18
    (straight_to _ _ _ rfl) .t0 32#64 (run_add _ .t0 .zero 0 32 rfl)
  let s19 := registerStep base 18 19 .t0 32#64 s18
  have ret19 : GPR.a0.read s19 = some random.status :=
    (read_registerStep _ _ _ _ _ _ _ (by decide : GPR.t0 ≠ .a0)).trans status18
  have bound19 : GPR.t0.read s19 = some 32#64 := read_registerStep_own _ _ _ _ _ _ (by decide)
  have stack19 : GPR.stack.read s19 = some (frame (sp initial)).base :=
    (read_registerStep _ _ _ _ _ _ _ (by decide : GPR.t0 ≠ .stack)).trans
      ((preserved18 .stack (by decide)).trans ((reg17 .stack (by decide) (by decide) (by decide) (by decide)).trans stack13))
  have err19 : GPR.s2.read s19 = some 8#64 :=
    (read_registerStep _ _ _ _ _ _ _ (by decide : GPR.t0 ≠ .s2)).trans
      ((preserved18 .s2 (by decide)).trans ((reg17 .s2 (by decide) (by decide) (by decide) (by decide)).trans status13))
  have check := branch_at e clock random 19 21 20 (by decide) at19 pc19
    .a0 .t0 random.status 32#64 ret19 bound19 false 6 rfl (branchRandomTarget base) (straight_to _ _ _ rfl)
  have body : s19.mem = bodyMemory p out now random s := by
    calc
      s19.mem = s18.mem := mem19
      _ = randomWrites p buffer random s17.mem := rfl
      _ = randomWrites p buffer random s13.mem := congrArg (randomWrites p buffer random)
        (mem17.trans (mem16.trans (mem15.trans mem14)))
      _ = bodyMemory p out now random s := ?_
    change randomWrites p buffer random (writeRAM _ (p.backing (out + (0 : BitVec 12).signExtend 64)) 8 now).mem = _
    simp only [bodyMemory, if_neg unusable]
    have same : (put s12 .nextPC (straight base 12)).mem = s.mem := mem12
    unfold writeRAM
    rw [same]
    simp [buffer]
  have head := step11.append (step12.append (step13.append (step14.append
    (step15.append (step16.append (step17.append step18))))))
  have storeEvent : .user (observed base 12 s12) = publicEvent base (sp initial) out 12 := by
    change s12.regs.get? .x9 = some out at out12
    unfold observed publicEvent
    simp only [out12, Option.getD_some]
    rfl
  dsimp only at check
  by_cases full : random.full
  · have statusEq := (random.status_eq_full).mpr full
    have branch : ((random.status == 32#64) == false) = false := by simp [statusEq]
    rw [branch] at check
    simp only [Bool.false_eq_true, ↓reduceIte] at check
    obtain ⟨at20, pc20, mem20, regs20, step19⟩ := check
    obtain ⟨at21, pc21, mem21, step20⟩ := reg_at e clock random 20 21 (by decide) at20 pc20
      (straight_to _ _ _ rfl) .s2 0#64 (run_add _ .s2 .zero 0 0 rfl)
    have status : GPR.s2.read (registerStep base 20 21 .s2 0#64 (branchState base 19 20 false s19)) = some 0#64 :=
      read_registerStep_own _ _ _ _ _ _ (by decide)
    refine ⟨_, _, at21, pc21, ?_, ?_, mem21.trans (mem20.trans body), ?_,
      head.append (step19.append step20)⟩
    · change GPR.s2.read (registerStep base 20 21 .s2 0#64 (branchState base 19 20 false s19)) = some (resultStatus now random)
      have result : resultStatus now random = 0#64 := if_pos ⟨unusable, full⟩
      rw [result]
      exact status
    · exact (read_registerStep _ _ _ _ _ _ _ (by decide : GPR.s2 ≠ .stack)).trans ((regs20 .stack).trans stack19)
    · change _ = bodyTrace base (sp initial) out now random
      simp only [bodyTrace, if_neg unusable, if_pos full, List.singleton_append, List.cons_append,
        List.nil_append, List.append_assoc]
      rw [show Observation.user (observed (pc initial) 12 (branchState (pc initial) 11 12 false s)) =
        publicEvent base (sp initial) out 12 from storeEvent]
      rfl
  · have statusNe : random.status ≠ 32#64 := fun same => full (random.status_eq_full.mp same)
    have branch : ((random.status == 32#64) == false) = true := by simp [statusNe]
    rw [branch] at check
    simp only [↓reduceIte] at check
    obtain ⟨at21, pc21, mem21, regs21, step19⟩ := check
    have status : GPR.s2.read (branchState base 19 21 true s19) = some 8#64 := (regs21 .s2).trans err19
    refine ⟨_, _, at21, pc21, ?_, (regs21 .stack).trans stack19, mem21.trans body, ?_, head.append step19⟩
    · change GPR.s2.read (branchState base 19 21 true s19) = some (resultStatus now random)
      have result : resultStatus now random = 8#64 := if_neg (fun h => full h.2)
      rw [result]
      exact status
    · change _ = bodyTrace base (sp initial) out now random
      simp only [bodyTrace, if_neg unusable, if_neg full, List.singleton_append, List.cons_append,
        List.nil_append, List.append_nil, List.append_assoc]
      rw [show Observation.user (observed (pc initial) 12 (branchState (pc initial) 11 12 false s)) =
        publicEvent base (sp initial) out 12 from storeEvent]
      rfl

end Discv5.ShellClock.RISCV64.Linux
