import Proofs.Discv5ShellNowARM64SystemPrologue
import Proofs.Discv5ActionARM64Scalar

namespace Discv5.ShellNow.ARM64.System

open Arm64 Discv5.Baseline

set_option maxRecDepth 7500
set_option maxHeartbeats 2500000

def winAllocated (s : State) : State :=
  ((saved s 4).writeReg64 .sp (output s)).setPC (sitePC s.pc 6)

def callerReady (target : Target) (s : State) : State :=
  match target with
  | .windows => ((winAllocated s).writeReg64 .x0 (output s)).setPC (sitePC s.pc 7)
  | .macos => ((saved s 4).writeReg64 .x0 4).advancePC

def atThunk (target : Target) (s : State) : State :=
  ((callerReady target s).writeReg64 .lr (resume target s.pc)).setPC (importPC target s.pc)

def resumed (target : Target) (api : Address) (c : Completion) (s : State) : State :=
  c.stateFor target (importedCall target api s (atThunk target s))

def prepareTrace (target : Target) (s : State) : List Observation :=
  match target with
  | .windows => [⟨sitePC s.pc 5, none, none, none⟩, ⟨sitePC s.pc 6, none, none, none⟩]
  | .macos => [⟨sitePC s.pc 5, none, none, none⟩]

def callTrace (target : Target) (api : Address) (s : State) : List Observation :=
  prepareTrace target s ++ [⟨sitePC s.pc (callSite target), none, none, none⟩] ++
    importTrace target api s.pc (output s)

theorem pre_call {target : Target} {api : Address} {c : Completion} {s : State}
    (entry : Entry target api s) :
    Segment target s.pc api (continuation s) c (saved s 4) (prepareTrace target s)
      (callerReady target s) := by
  cases target
  · have first : (program .windows s.pc).evalInst (instructions .windows)[5]! (saved s 4) = winAllocated s := by
      change (program .windows s.pc).evalInst (.addSubImm .W64 .SUB .sp .sp 16 false) (saved s 4) = _
      have arithmetic := Discv5.Action.ARM64.sub_imm s.pc (saved s 4) .sp .sp 16
      refine arithmetic.trans ?_
      change ((saved s 4).writeReg64 .sp (output s)).setPC (sitePC s.pc 5 + 4#64) = _
      rw [site_succ]
      rfl
    have second : (program .windows s.pc).evalInst (instructions .windows)[6]! (winAllocated s) =
        callerReady .windows s := by
      change (program .windows s.pc).evalInst (.addSubImm .W64 .ADD .x0 .sp 0 false) (winAllocated s) = _
      have arithmetic := Discv5.Bucket.ARM64.add_imm s.pc (winAllocated s) .x0 .sp 0
      refine arithmetic.trans ?_
      change ((winAllocated s).writeReg64 .x0 (output s + 0#64)).setPC (sitePC s.pc 6 + 4#64) = _
      rw [site_succ, BitVec.add_zero]
      rfl
    exact (main_step (c := c) (u := saved s 4) entry ⟨5,by decide⟩ rfl entry.running (frame_saved s 4 (by decide)) first).append
      (main_step (c := c) (u := winAllocated s) entry ⟨6,by decide⟩ rfl entry.running (frame_saved s 4 (by decide)) second)
  · have step := main_step (c := c) (u := saved s 4) entry ⟨5,by decide⟩ rfl entry.running
        (frame_saved s 4 (by decide))
        (show (program .macos s.pc).evalInst (instructions .macos)[5]! (saved s 4) = callerReady .macos s from rfl)
    exact step

theorem call {target : Target} {api : Address} {s : State} (c : Completion) (entry : Entry target api s) :
    Segment target s.pc api (continuation s) c (saved s 4) (callTrace target api s) (resumed target api c s) := by
  have readyPC : (callerReady target s).pc = sitePC s.pc (callSite target) := by
    cases target
    · rfl
    · change sitePC s.pc 5 + 4#64 = _
      rw [site_succ]
      rfl
  have site : callSite target < (words target).length := by cases target <;> decide +kernel
  have enc : (instructions target)[callSite target]! = .bl (branchDelta target) := by
    cases target <;> rfl
  have transfer : (program target s.pc).evalInst (instructions target)[callSite target]! (callerReady target s) =
      atThunk target s := by
    rw [enc]
    let u := callerReady target s
    change (u.writeReg64 .lr (u.pc + 4#64)).setPC (u.pc + branchDelta target) = _
    rw [show u.pc = sitePC s.pc (callSite target) from readyPC, site_succ]
    rfl
  have frameReady : Frame s (callerReady target s).mem target := by
    cases target <;> exact frame_saved s 4 (by decide)
  have live : (callerReady target s).status = .Running := by cases target <;> exact entry.running
  have jump := main_step (c := c) entry ⟨callSite target,site⟩ readyPC live frameReady transfer
  rw [enc] at jump
  change Segment target s.pc api (continuation s) c (callerReady target s)
    [⟨(callerReady target s).pc, none, none, none⟩] (atThunk target s) at jump
  rw [readyPC] at jump
  have args : CallPermitted target (atThunk target s) := by cases target <;> first | trivial | rfl
  have boundary := execute_import c entry (u := atThunk target s) frameReady live rfl rfl args
  cases target <;> exact (pre_call entry).append jump |>.append boundary

def leaveSite : Target → Nat
  | .windows => 12
  | .macos => 10

def macLow (base : Address) (u : State) : State :=
  (u.writeReg64 (.gpr 9) 16960).setPC (sitePC base 8)

def macHigh (base : Address) (u : State) : State :=
  ((macLow base u).writeReg64 (.gpr 9) 1000000).setPC (sitePC base 9)

def macSummary (base : Address) (u : State) : State :=
  ((macHigh base u).writeReg64 .x0 (result .macos (u.readReg64 .x0))).advancePC

def winLoad (base : Address) (u : State) (value : Address) : State :=
  (u.writeReg64 .x0 value).setPC (sitePC base 9)

def winDenominator (base : Address) (u : State) (value : Address) : State :=
  ((winLoad base u value).writeReg64 (.gpr 9) 10000).setPC (sitePC base 10)

def winQuotient (base : Address) (u : State) (value : Address) : State :=
  ((winDenominator base u value).writeReg64 .x0 (result .windows value)).advancePC

def winSummary (s u : State) (value : Address) : State :=
  ((winQuotient s.pc u value).writeReg64 .sp (stack s)).setPC (sitePC s.pc 12)

theorem output_eq (s : State) : output s = s.sp - 80#64 := by
  unfold output stack
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem output_aligned {api : Address} {s : State} (entry : Entry .windows api s) :
    (output s).toNat % 16 = 0 := by
  rw [output_eq, BitVec.toNat_sub_of_le (show 80 ≤ s.sp.toNat from entry.lower)]
  have := entry.stackAligned
  have := (show 80 ≤ s.sp.toNat from entry.lower)
  change (s.sp.toNat - 80) % 16 = 0
  omega

theorem output_frame (s : State) (x : Address) :
    Frame s ((saved s 4).mem.write64 (output s) x) .windows := by
  have frame : Frame s (saved s 4).mem .windows := frame_saved s 4 (by decide)
  refine ⟨?_, ?_⟩
  · intro a outside
    have safe : ¬ Discv5.ShellSockaddr.ARM64.Within (output s) 8 a :=
      fun access => outside (Or.inr access)
    exact (Discv5.Bucket.ARM64.write64_outside _ _ _ _ safe).trans (frame.1 a outside)
  · intro a
    rw [Discv5.Bucket.ARM64.write64_bytes]
    exact (Discv5.Copy.ARM64.writeBytes_perm _ _ a _).trans (frame.2 a)

def summary (target : Target) (api : Address) (c : Completion) (s : State) : State :=
  match target with
  | .windows => winSummary s (resumed .windows api c s) c.value
  | .macos => macSummary s.pc (resumed .macos api c s)

def adjustTrace (target : Target) (s : State) : List Observation :=
  match target with
  | .windows =>
    [⟨sitePC s.pc 8, some (output s, 8), none, none⟩, ⟨sitePC s.pc 9, none, none, none⟩,
     ⟨sitePC s.pc 10, none, none, none⟩, ⟨sitePC s.pc 11, none, none, none⟩]
  | .macos =>
    [⟨sitePC s.pc 7, none, none, none⟩, ⟨sitePC s.pc 8, none, none, none⟩, ⟨sitePC s.pc 9, none, none, none⟩]

private theorem adjust_windows {api : Address} {s : State} {c : Completion}
    (entry : Entry .windows api s) :
    Segment .windows s.pc api (continuation s) c (resumed .windows api c s)
      (adjustTrace .windows s) (summary .windows api c s) := by
  let u := resumed .windows api c s
  have loadedFrame : Frame s u.mem .windows := output_frame s c.value
  have mem_eq : u.mem = (saved s 4).mem.write64 (output s) c.value := rfl
  have aligned : u.spAligned = true := Discv5.Bucket.ARM64.sp_aligned (output_aligned entry)
  have grant : u.mem.canRead (output s) 8 = true := by
    rw [mem_eq, Discv5.Bucket.ARM64.write64_bytes]
    apply Discv5.Bucket.ARM64.write_bytes_preserves_read
    apply Discv5.Bucket.ARM64.write_bytes_preserves_read
    exact (output_permissions entry).1
  have read : u.mem.read64 (output s) = c.value := by
    rw [mem_eq, Discv5.Bucket.ARM64.read64_write64]
  have live : u.status = .Running := entry.running
  have readStep : (program .windows s.pc).evalInst (instructions .windows)[8]! u = winLoad s.pc u c.value := by
    change (if !u.spAligned then _ else _) = _
    rw [aligned]
    change (if !u.mem.canRead (output s + 0#64) 8 then _ else _) = _
    rw [BitVec.add_zero, grant]
    simp only [Bool.not_true, Bool.false_eq_true, if_false, Memory.readSized]
    change (u.writeReg64 .x0 (u.mem.read64 (output s + 0#64))).setPC (sitePC s.pc 8 + 4#64) = _
    rw [BitVec.add_zero, read, site_succ]
    rfl
  have second : (program .windows s.pc).evalInst (instructions .windows)[9]! (winLoad s.pc u c.value) =
      winDenominator s.pc u c.value := by
    change ((winLoad s.pc u c.value).writeReg64 (.gpr 9) 10000).setPC (sitePC s.pc 9 + 4#64) = _
    rw [site_succ]
    rfl
  have third : (program .windows s.pc).evalInst (instructions .windows)[10]! (winDenominator s.pc u c.value) =
      winQuotient s.pc u c.value := rfl
  have fourth : (program .windows s.pc).evalInst (instructions .windows)[11]! (winQuotient s.pc u c.value) =
      winSummary s u c.value := by
    change (program .windows s.pc).evalInst (.addSubImm .W64 .ADD .sp .sp 16 false)
      (winQuotient s.pc u c.value) = _
    have arithmetic := Discv5.Bucket.ARM64.add_imm s.pc (winQuotient s.pc u c.value) .sp .sp 16
    refine arithmetic.trans ?_
    change ((winQuotient s.pc u c.value).writeReg64 .sp (output s + 16#64)).setPC
      (sitePC s.pc 10 + 4#64 + 4#64) = _
    rw [site_succ, site_succ, show output s + 16#64 = stack s from BitVec.sub_add_cancel _ _]
    rfl
  have pc11 : (winQuotient s.pc u c.value).pc = sitePC s.pc 11 := by
    change sitePC s.pc 10 + 4#64 = _
    rw [site_succ]
  have one := main_step (c := c) (u := u) entry ⟨8, by decide⟩ (show u.pc = _ from rfl) live loadedFrame readStep
  change Segment .windows s.pc api (continuation s) c u
    [⟨sitePC s.pc 8, some (output s + 0#64, 8), none, none⟩] (winLoad s.pc u c.value) at one
  rw [BitVec.add_zero] at one
  have two := main_step (c := c) (u := winLoad s.pc u c.value) entry ⟨9,by decide⟩ rfl live loadedFrame second
  have three := main_step (c := c) (u := winDenominator s.pc u c.value) entry ⟨10,by decide⟩ rfl live loadedFrame third
  have four := main_step (c := c) (u := winQuotient s.pc u c.value) entry ⟨11,by decide⟩ pc11 live loadedFrame fourth
  change Segment .windows s.pc api (continuation s) c (winQuotient s.pc u c.value)
    [⟨(winQuotient s.pc u c.value).pc, none, none, none⟩] (winSummary s u c.value) at four
  rw [pc11] at four
  exact one.append (two.append (three.append four))

theorem summarized_pc (target : Target) (api : Address) (c : Completion) (s : State) :
    (summary target api c s).pc = sitePC s.pc (leaveSite target) := by
  cases target
  · rfl
  · change sitePC s.pc 9 + 4#64 = _
    rw [site_succ]
    rfl

theorem narrowed (target : Target) (api : Address) (c : Completion) (s : State) :
    (summary target api c s).readReg64 .x0 = result target c.value := by
  cases target <;> rfl

private theorem adjust_mac {api : Address} {s u : State} {c : Completion}
    (entry : Entry .macos api s) (frame : Frame s u.mem .macos) (live : u.status = .Running)
    (atSite : u.pc = sitePC s.pc 7) :
    Segment .macos s.pc api (continuation s) c u (adjustTrace .macos s) (macSummary s.pc u) := by
  let low := macLow s.pc u
  let mid := macHigh s.pc u
  have lowStep : (program .macos s.pc).evalInst (instructions .macos)[7]! u = low := by
    change (u.writeReg64 (.gpr 9) 16960).setPC (u.pc + 4#64) = _
    rw [atSite,site_succ]
    rfl
  have highStep : (program .macos s.pc).evalInst (instructions .macos)[8]! low = mid := by
    change (low.writeReg64 (.gpr 9)
      ((16960#64 &&& ~~~(0xffff#64 <<< (16 : Nat))) ||| (15#64 <<< (16 : Nat)))).setPC
      (sitePC s.pc 8 + 4#64) = _
    rw [site_succ]
    rfl
  have quotient : (program .macos s.pc).evalInst (instructions .macos)[9]! mid = macSummary s.pc u := rfl
  have one := main_step (u := u) (c := c) entry ⟨7, by decide⟩ atSite live frame lowStep
  change Segment .macos s.pc api (continuation s) c u [⟨u.pc, none, none, none⟩] low at one
  rw [atSite] at one
  have two := main_step (u := low) (c := c) entry ⟨8, by decide⟩ rfl live frame highStep
  have three := main_step (u := mid) (c := c) entry ⟨9, by decide⟩ rfl live frame quotient
  exact one.append (two.append three)

theorem summarize {target : Target} {api : Address} {s : State} (c : Completion)
    (entry : Entry target api s) :
    Segment target s.pc api (continuation s) c (resumed target api c s) (adjustTrace target s)
      (summary target api c s) := by
  cases target
  · exact adjust_windows entry
  · exact adjust_mac (u := resumed .macos api c s) entry (frame_saved s 4 (by decide)) entry.running rfl

end Discv5.ShellNow.ARM64.System
