import Proofs.Discv5ShellNowARM64SystemPrologue

namespace Discv5.ShellNow.ARM64.System

open Arm64 Discv5.Baseline

set_option maxRecDepth 7500
set_option maxHeartbeats 2500000

def callerReady (target : Target) (s : State) : State :=
  match target with
  | .windows => saved s 4
  | .macos => ((saved s 4).writeReg64 .x0 6).advancePC

def atThunk (target : Target) (s : State) : State :=
  ((callerReady target s).writeReg64 .lr (resume target s.pc)).setPC (importPC target s.pc)

def resumed (target : Target) (api : Address) (c : Completion) (s : State) : State :=
  c.state (importedCall target api s (atThunk target s))

def callTrace (target : Target) (api : Address) (s : State) : List Observation :=
  (match target with
   | .windows => []
   | .macos => [⟨sitePC s.pc 5, none, none, none⟩]) ++
    [⟨sitePC s.pc (callSite target), none, none, none⟩] ++ importTrace target api s.pc

theorem pre_call {target : Target} {api : Address} {c : Completion} {s : State}
    (entry : Entry target api s) :
    Segment target s.pc api (continuation s) c (saved s 4)
      (match target with
       | .windows => []
       | .macos => [⟨sitePC s.pc 5, none, none, none⟩])
      (callerReady target s) := by
  cases target
  · exact .empty _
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
  have frameReady : Frame s (callerReady target s).mem := by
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
  | .windows => 6
  | .macos => 10

def macLow (base : Address) (u : State) : State :=
  (u.writeReg64 (.gpr 9) 16960).setPC (sitePC base 8)

def macHigh (base : Address) (u : State) : State :=
  ((macLow base u).writeReg64 (.gpr 9) 1000000).setPC (sitePC base 9)

def macSummary (base : Address) (u : State) : State :=
  ((macHigh base u).writeReg64 .x0 (result .macos (u.readReg64 .x0))).advancePC

def summary (target : Target) (api : Address) (c : Completion) (s : State) : State :=
  match target with
  | .windows => resumed .windows api c s
  | .macos => macSummary s.pc (resumed .macos api c s)

def adjustTrace (target : Target) (s : State) : List Observation :=
  match target with
  | .windows => []
  | .macos =>
    [⟨sitePC s.pc 7, none, none, none⟩, ⟨sitePC s.pc 8, none, none, none⟩, ⟨sitePC s.pc 9, none, none, none⟩]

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
    (entry : Entry .macos api s) (frame : Frame s u.mem) (live : u.status = .Running)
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
  · exact .empty _
  · exact adjust_mac (u := resumed .macos api c s) entry (frame_saved s 4 (by decide)) entry.running rfl

end Discv5.ShellNow.ARM64.System
