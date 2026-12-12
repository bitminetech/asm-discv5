import Proofs.Discv5ShellCloseX86_64MacOSCall

namespace Discv5.ShellClose.X86_64.MacOS

open X86 Discv5.Baseline
open Discv5.ShellClose.Linux (Socket DescriptorTable)
open Discv5.ShellClose.MacOS (Completion)
open Discv5.Bucket.X86_64 (push_effect)

set_option maxRecDepth 5500
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def putIndex (u : Cpu) : Cpu := (u.push .q bindIndex).setRip (u.rip + 5)
def enterCommon (base : Val) (u : Cpu) : Cpu := u.setRip (commonPC base)

def setCookie (base : Val) (u : Cpu) : Cpu :=
  {u with regs := {u.regs with r11 := loaderCookie base}, rip := u.rip + 7}

def putCookie (u : Cpu) : Cpu := (u.push .q u.regs.r11).setRip (u.rip + 2)

def helperReady (base : Val) (u : Cpu) : Cpu :=
  putCookie (setCookie base (enterCommon base (putIndex u)))

def helperTrace (base : Val) (u : Cpu) : List Observation :=
  let i := putIndex u
  let j := enterCommon base i
  let k := setCookie base j
  let l := helperReady base u
  [observe u (Site.helper 0).opcode, observe i (Site.helper 1).opcode,
   observe j (Site.common 0).opcode, observe k (Site.common 1).opcode,
   observe l (Site.common 2).opcode]

def atBinder (base : Val) (loader : Loader) (u : Cpu) : Cpu :=
  (helperReady base u).setRip loader.binderAPI

theorem setRip_mem (u : Cpu) (pc : Val) : (u.setRip pc).mem = u.mem := rfl
theorem setRip_live (u : Cpu) (pc : Val) : (u.setRip pc).ms = u.ms := rfl

private theorem helperEnd {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {regs : Registers} {c : Completion} {s v : Cpu} (entry : Entry g loader owned table s)
    (live : v.ms = none) (stable : Stable s v.mem) (pc : v.rip = commonPC s.rip + 9)
    (pointer : v.mem.readSize .q (binderSlot s.rip) = loader.binderAPI) :
    Prefix s.rip (continuation s) loader regs c v [observe v (Site.common 2).opcode]
      (v.setRip loader.binderAPI) := by
  have contents : v.mem.readSize .q (v.rip + 6 + 0x2f7d) = loader.binderAPI := by
    rw [pc, BitVec.add_assoc (commonPC s.rip) 9 6]
    exact pointer
  have target := (entry.executableReturns loader.binderAPI (by simp)).1
  exact executeSite entry (.common 2) live stable pc (ripJump_effect v _ _ live contents target)

theorem pushIndex_effect (u : Cpu) (live : u.ms = none) :
    step (Site.helper 0).opcode u = putIndex u := by
  change step ⟨.push .q (.imm bindIndex), 5⟩ u = _
  simp [step, Cpu.stopped, live, Cpu.readOperand, Value.trunc, Size.mask, putIndex, bindIndex]

theorem enterCommon_effect (base : Val) (u : Cpu) (live : u.ms = none)
    (target : u.rip + 5 + (-0x56#64) = commonPC base)
    (checked : canonical (commonPC base) = true) :
    step (Site.helper 1).opcode u = enterCommon base u := by
  change step ⟨.jmp (.rel (-0x56#64)),5⟩ u = _
  simp [step, Cpu.stopped, live]
  change u.setRipChecked (u.rip + 5 + (-0x56#64)) = _
  rw [target]
  simp [Cpu.setRipChecked, Cpu.setRip, checked, enterCommon, live]

theorem setCookie_effect (base : Val) (u : Cpu) (live : u.ms = none) (pc : u.rip = commonPC base) :
    step (Site.common 0).opcode u = setCookie base u := by
  change step ⟨.lea .q .r11 {ripRel := true, disp := 0x4045},7⟩ u = _
  rw [step_lea (s := u) (len := 7) .q .r11 _ live rfl]
  simp [setCookie, loaderCookie, Cpu.setReg, Cpu.setRip, Value.writeView, Value.trunc, Size.mask,
    Regs.set, Ea.addr, Ea.offset, pc, BitVec.and_allOnes]

theorem putCookie_effect (u : Cpu) (live : u.ms = none) :
    step (Site.common 1).opcode u = putCookie u :=
  push_effect u .r11 2 live

theorem executeHelper {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {regs : Registers} {c : Completion} {s u : Cpu} (entry : Entry g loader owned table s)
    (live : u.ms = none) (pc : u.rip = helperPC s.rip)
    (stable : Stable s u.mem) (indexStable : Stable s (putIndex u).mem)
    (cookieStable : Stable s (atBinder s.rip loader u).mem)
    (pointer : (atBinder s.rip loader u).mem.readSize .q (binderSlot s.rip) = loader.binderAPI) :
    Prefix s.rip (continuation s) loader regs c u (helperTrace s.rip u) (atBinder s.rip loader u) := by
  let i := putIndex u
  let j := enterCommon s.rip i
  let k := setCookie s.rip j
  let l := helperReady s.rip u
  have pi : i.rip = helperPC s.rip + 5 := by change u.rip + 5 = _; rw [pc]
  have pj : j.rip = commonPC s.rip := rfl
  have pk : k.rip = commonPC s.rip + 7 := rfl
  have pl : l.rip = commonPC s.rip + 9 := by
    change k.rip + 2 = _
    rw [pk, BitVec.add_assoc]
    rfl
  have toCommon : i.rip + 5 + (-0x56#64) = commonPC s.rip := by
    rw [pi]
    change helperPC s.rip + 5 + 5 + (-0x56#64) = helperPC s.rip - 0x4c
    rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rfl
  have commonCanonical := siteCanonical entry (.common 0)
  change canonical (commonPC s.rip + 0#64) = true at commonCanonical
  rw [BitVec.add_zero] at commonCanonical
  have memEq : (atBinder s.rip loader u).mem = l.mem := setRip_mem l loader.binderAPI
  have stableEnd : Stable s l.mem := memEq ▸ cookieStable
  have pointerEnd : l.mem.readSize .q (binderSlot s.rip) = loader.binderAPI := memEq ▸ pointer
  have pc0 : u.rip = (Site.helper 0).address s.rip := by
    change u.rip = helperPC s.rip + 0#64
    rw [BitVec.add_zero]
    exact pc
  have a := executeSite (regs := regs) (c := c) (u := u) (t := i) entry (.helper 0) live stable
    pc0 (pushIndex_effect u live)
  have b := executeSite (regs := regs) (c := c) (u := i) entry (.helper 1) live indexStable pi
    (enterCommon_effect s.rip i live toCommon commonCanonical)
  have d := executeSite (regs := regs) (c := c) (u := j) entry (.common 0) live indexStable
    (show j.rip = commonPC s.rip + 0#64 by rw [BitVec.add_zero]; exact pj) (setCookie_effect s.rip j live pj)
  have e := executeSite (regs := regs) (c := c) (u := k) entry (.common 1) live indexStable pk (putCookie_effect k live)
  have f := helperEnd (regs := regs) (c := c) (v := l) entry live stableEnd pl pointerEnd
  exact a.append (b.append (d.append (e.append f)))

end Discv5.ShellClose.X86_64.MacOS
