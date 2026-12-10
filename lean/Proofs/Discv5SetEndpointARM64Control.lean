import Proofs.Discv5SetEndpointARM64Dispatch
import Proofs.Discv5SetEndpointEthLib

namespace Discv5.SetEndpoint.ARM64
open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt write_same write_other)
open Discv5.Model.Closer.ARM64 (compareFlags compare_carry)

set_option maxRecDepth 9000
set_option maxHeartbeats 1800000

theorem Cursor.jump {initial s : State} {i j : Site} (entry : Entry initial) (here : Cursor initial i s)
    (delta : Address) (code : instructions[i.val]! = .b delta)
    (edge : BitVec.ofNat 64 (4*i.val)+delta = BitVec.ofNat 64 (4*j.val)) :
    let t := s.setPC (sitePC initial.pc j)
    Replay initial.pc (continuation initial) s [marked initial i] t ∧ Cursor initial j t := by
  have effect : (program initial.pc).evalInst instructions[i.val]! s = s.setPC (sitePC initial.pc j) := by
    rw [code]
    change s.setPC (s.pc+delta) = _
    rw [here.pc,site_edge _ _ _ delta edge]
  have path := here.retire (j:=j) entry effect rfl rfl rfl
  rw [code] at path
  change (Replay initial.pc (continuation initial) s [.caller ⟨s.pc,none,none⟩] _ ∧ Cursor initial j _) at path
  rwa [here.pc] at path

theorem Cursor.mergeStatus {initial s : State} {i j : Site} (entry : Entry initial) (here : Cursor initial i s)
    (code : instructions[i.val]! = .logicalShift .W64 .ORR (.gpr 24) (.gpr 24) .x0 .LSL 0)
    (edge : BitVec.ofNat 64 (4*i.val)+4#64 = BitVec.ofNat 64 (4*j.val)) :
    let t := writeAt s 24 (s.readReg64 (.gpr 24) ||| s.readReg64 .x0) (sitePC initial.pc j)
    Replay initial.pc (continuation initial) s [marked initial i] t ∧ Cursor initial j t := by
  have effect : (program initial.pc).evalInst instructions[i.val]! s =
      writeAt s 24 (s.readReg64 (.gpr 24) ||| s.readReg64 .x0) (sitePC initial.pc j) := by
    rw [code]
    change writeAt s 24 (s.readReg64 (.gpr 24) ||| (s.readReg64 .x0 <<< (0:Nat))) (s.pc+4#64) = _
    rw [BitVec.shiftLeft_zero,here.pc,site_edge _ _ _ 4#64 edge]
  have path := here.retire (j:=j) entry effect rfl rfl rfl
  rw [code] at path
  change (Replay initial.pc (continuation initial) s [.caller ⟨s.pc,none,none⟩] _ ∧ Cursor initial j _) at path
  rwa [here.pc] at path

theorem test_port {initial s : State} (entry : Entry initial) (here : Cursor initial 35 s) :
    let target : Site := if s.readReg64 (.gpr 9) = 0#64 then 51 else 36
    let t := s.setPC (sitePC initial.pc target)
    Replay initial.pc (continuation initial) s [marked initial 35] t ∧ Cursor initial target t := by
  let target : Site := if s.readReg64 (.gpr 9) = 0#64 then 51 else 36
  have effect : (program initial.pc).evalInst instructions[35]! s = s.setPC (sitePC initial.pc target) := by
    change (if s.readReg64 (.gpr 9) == 0#64 then s.setPC (s.pc+64#64) else s.advancePC) = _
    by_cases zero : s.readReg64 (.gpr 9) = 0#64
    · rw [if_pos (beq_iff_eq.mpr zero),here.pc,site_edge _ 35 51 64#64 (by decide)]
      simp only [target,if_pos zero]
    · rw [if_neg (fun same => zero (beq_iff_eq.mp same))]
      change s.setPC (s.pc+4#64) = _
      rw [here.pc,site_edge _ 35 36 4#64 (by decide)]
      simp only [target,if_neg zero]
  have path := here.retire (j:=target) entry effect rfl rfl rfl
  change (Replay initial.pc (continuation initial) s [.caller ⟨s.pc,none,none⟩] _ ∧ Cursor initial target _) at path
  rwa [here.pc] at path

def chooseWidth (initial s : State) : State :=
  let a := writeAt s 10 2#64 (sitePC initial.pc 37)
  let b := writeAt a 11 1#64 (sitePC initial.pc 38)
  let x := s.readReg64 (.gpr 9)
  let c := compareAt b x 256#64 (sitePC initial.pc 39)
  writeAt c 23 (BitVec.ofNat 64 (portWidth x.toNat)) (sitePC initial.pc 40)

theorem choose_width {initial s : State} (entry : Entry initial) (here : Cursor initial 36 s) :
    Replay initial.pc (continuation initial) s [marked initial 36,marked initial 37,marked initial 38,marked initial 39]
      (chooseWidth initial s) ∧ Cursor initial 40 (chooseWidth initial s) := by
  let a := writeAt s 10 2#64 (sitePC initial.pc 37)
  let b := writeAt a 11 1#64 (sitePC initial.pc 38)
  let x := s.readReg64 (.gpr 9)
  let c := compareAt b x 256#64 (sitePC initial.pc 39)
  obtain ⟨first,ca⟩ := here.literal (j:=37) entry 10 2 (by decide) rfl (by decide)
  obtain ⟨second,cb⟩ := ca.literal (j:=38) entry 11 1 (by decide) rfl (by decide)
  have reg : b.readReg64 (.gpr 9) = x := by
    unfold b a
    rw [write_other _ 11 9 _ _ (by decide),write_other _ 10 9 _ _ (by decide)]
  have cmp : (program initial.pc).evalInst instructions[38]! b = c := by
    change compareAt b (b.readReg64 (.gpr 9)) 256#64 (b.pc+4#64) = _
    rw [reg,show b.pc = sitePC initial.pc 38 from rfl,site_edge _ 38 39 4#64 (by decide)]
  obtain ⟨third,cc⟩ := Cursor.retire (j:=39) entry cb cmp rfl rfl rfl
  have flags : c.pstate.c = !(decide (x.toNat < 256)) := by
    change (compareFlags x 256#64).c = _
    rw [compare_carry]
    by_cases small : x.toNat < 256
    · simp only [decide_eq_true small,Bool.not_true]
      change decide (256 ≤ x.toNat) = false
      exact decide_eq_false_iff_not.mpr (by omega)
    · simp only [decide_eq_false_iff_not.mpr small,Bool.not_false]
      change decide (256 ≤ x.toNat) = true
      exact decide_eq_true (by omega)
  have selected : (program initial.pc).evalInst instructions[39]! c = chooseWidth initial s := by
    change writeAt c 23 (if !c.pstate.c then c.readReg64 (.gpr 11) else c.readReg64 (.gpr 10))
      (c.pc+4#64) = _
    have one : c.readReg64 (.gpr 11) = 1#64 := write_same a 11 1#64 (sitePC initial.pc 38) (by decide)
    have two : c.readReg64 (.gpr 10) = 2#64 := by
      change b.readReg64 (.gpr 10) = _
      rw [show b = writeAt a 11 1#64 (sitePC initial.pc 38) from rfl,
        write_other a 11 10 1#64 (sitePC initial.pc 38) (by decide)]
      exact write_same s 10 2#64 (sitePC initial.pc 37) (by decide)
    rw [flags,one,two,cc.pc,site_edge _ 39 40 4#64 (by decide)]
    change writeAt c 23 (if !(!decide (x.toNat < 256)) then 1#64 else 2#64) (sitePC initial.pc 40) =
      writeAt c 23 (BitVec.ofNat 64 (portWidth x.toNat)) (sitePC initial.pc 40)
    by_cases small : x.toNat < 256
    · rw [decide_eq_true small,portWidth,if_pos small]
      rfl
    · rw [decide_eq_false_iff_not.mpr small,portWidth,if_neg small]
      rfl
  obtain ⟨fourth,done⟩ := cc.retire (j:=40) entry selected rfl rfl rfl
  exact ⟨first.append (second.append (third.append fourth)),done⟩

end Discv5.SetEndpoint.ARM64
