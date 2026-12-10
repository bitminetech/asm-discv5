import Proofs.Discv5ShellCloseX86_64MacOSBranch

namespace Discv5.ShellClose.X86_64.MacOS

open X86 Discv5.Baseline
open Discv5.ShellClose.Linux (Socket DescriptorTable)
open Discv5.ShellClose.MacOS (Completion Binding)
open Discv5.Bucket.X86_64 (call_effect)

set_option maxRecDepth 4000

def callStub (base : Val) (u : Cpu) : Cpu :=
  (u.push .q (resume base)).setRip (stubPC base)

theorem callStub_effect (base : Val) (u : Cpu) (live : u.ms = none)
    (next : u.rip + 5#64 = resume base)
    (target : canonical (u.rip + 5#64 + 0x55ee) = true) :
    step (wrap 13).opcode u = callStub base u := by
  change step ⟨.call (.rel 0x55ee),5⟩ u = _
  rw [call_effect _ _ live target, next]
  rfl

def callTrace (u : Cpu) : List Observation :=
  [observe u (wrap 11).opcode, observe (clearSocket u) (wrap 12).opcode,
   observe (fdArg (clearSocket u)) (wrap 13).opcode]

theorem siteCanonical {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : Cpu} (entry : Entry g loader owned table s) (i : Site) :
    canonical (i.address s.rip) = true :=
  (entry.execGrant _ (i.region s.rip) _ (site_contains entry i)).1

theorem executeCall {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {regs : Registers} {c : Completion} {s u : Cpu}
    (entry : Entry g loader owned table s) (live : u.ms = none)
    (stable : Stable s u.mem) (clearedStable : Stable s (clearSocket u).mem)
    (pc : u.rip = s.rip + 26) :
    Prefix s.rip (continuation s) loader regs c u (callTrace u)
      (callStub s.rip (fdArg (clearSocket u))) := by
  have pc12 : (clearSocket u).rip = s.rip + 33 := by
    change u.rip + 7 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have pc13 : (fdArg (clearSocket u)).rip = s.rip + 35 := by
    change (clearSocket u).rip + 2 = _
    rw [pc12, BitVec.add_assoc]
    rfl
  have returnPC : (fdArg (clearSocket u)).rip + 5 = resume s.rip := by
    rw [pc13, BitVec.add_assoc]
    rfl
  have target : canonical ((fdArg (clearSocket u)).rip + 5 + 0x55ee) = true := by
    rw [returnPC]
    have stub := siteCanonical entry .stub
    change canonical (stubPC s.rip + 0#64) = true at stub
    rwa [BitVec.add_zero] at stub
  have callExec := callStub_effect s.rip (fdArg (clearSocket u)) live returnPC target
  have a := executeSite (regs := regs) (c := c) entry (wrap 11) live stable pc (clear_effect u live)
  have b := executeSite (regs := regs) (c := c) (u := clearSocket u)
    entry (wrap 12) live clearedStable pc12 (fd_effect (clearSocket u) live)
  have d := executeSite (regs := regs) (c := c) (u := fdArg (clearSocket u))
    entry (wrap 13) live clearedStable pc13 callExec
  exact a.append (b.append d)

def importTarget (loader : Loader) (base : Val) : Val :=
  loader.binding.address (helperPC base) loader.closeAPI

theorem ripJump_effect (u : Cpu) (disp value : Val) (live : u.ms = none)
    (contents : u.mem.readSize .q (u.rip + 6 + disp) = value)
    (target : canonical value = true) :
    step (ripJump disp) u = u.setRip value := by
  simp [ripJump, step, Cpu.stopped, live, Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset]
  change u.setRipChecked (u.mem.readSize .q (u.rip + 6 + disp)) = u.setRip value
  rw [contents]
  simp [Cpu.setRipChecked, Cpu.setRip, target]

theorem executeStub {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {regs : Registers} {c : Completion} {s u : Cpu} (entry : Entry g loader owned table s)
    (live : u.ms = none) (stable : Stable s u.mem) (pc : u.rip = stubPC s.rip)
    (pointer : u.mem.readSize .q (lazySlot s.rip) = importTarget loader s.rip) :
    Prefix s.rip (continuation s) loader regs c u [observe u Site.stub.opcode]
      (u.setRip (importTarget loader s.rip)) := by
  have target : canonical (importTarget loader s.rip) = true := by
    cases mode : loader.binding with
    | unresolved =>
      simp only [importTarget, mode, Binding.address]
      have helper := siteCanonical entry (.helper 0)
      change canonical (helperPC s.rip + 0#64) = true at helper
      rwa [BitVec.add_zero] at helper
    | resolved =>
      simp only [importTarget, mode, Binding.address]
      exact (entry.executableReturns _ (by simp)).1
  have effect : step Site.stub.opcode u = u.setRip (importTarget loader s.rip) := by
    change step (ripJump 0x42a4) u = _
    apply ripJump_effect u _ _ live _ target
    rw [pc]
    exact pointer
  apply executeSite entry .stub live stable _ effect
  change u.rip = stubPC s.rip + 0#64
  rwa [BitVec.add_zero]

end Discv5.ShellClose.X86_64.MacOS
