import Proofs.Discv5ShellCloseX86_64MacOSPrologue
import Proofs.Discv5ShellCloseX86_64LinuxSteps

namespace Discv5.ShellClose.X86_64.MacOS

open X86 Discv5.Baseline
open Discv5.ShellClose.Linux (Socket DescriptorTable closed slot)
open Discv5.ShellClose.MacOS (Completion)
open Discv5.ShellClose.X86_64.Linux (test_effect testedSocket)

set_option linter.unusedSimpArgs false

def contextArg (u : Cpu) : Cpu :=
  {u with regs := {u.regs with rbx := u.regs.rdi}, rip := u.rip + 3}

def loadSocket (u : Cpu) : Cpu :=
  {u with regs := {u.regs with rax := u.mem.readSize .q u.regs.rbx}, rip := u.rip + 3}

def branches (u : Cpu) : Cpu :=
  {u with rip := if u.flags.zf then u.rip + 2 + 14 else u.rip + 2}

def clearSocket (u : Cpu) : Cpu :=
  {u with mem := u.mem.writeSize .q u.regs.rbx closed, rip := u.rip + 7}

def fdArg (u : Cpu) : Cpu :=
  {u with regs := {u.regs with rdi := Value.trunc .d u.regs.rax}, rip := u.rip + 2}

private theorem full_mask (x : Val) : x &&& Size.mask .q = x := BitVec.and_allOnes
private theorem full_bits (x : Val) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes

theorem context_effect (u : Cpu) (live : u.ms = none) :
    step (wrap 7).opcode u = contextArg u := by
  change step ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩ u = _
  rw [step_mov_reg_reg .q .rbx .rdi live]
  simp [contextArg, Cpu.getReg, Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask, full_mask, full_bits]

theorem socket_effect (u : Cpu) (live : u.ms = none) :
    step (wrap 8).opcode u = loadSocket u := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rbx}), 3⟩ u = _
  rw [step_mov_reg_mem .q .rax _ live rfl]
  simp [loadSocket, Value.writeView, Value.trunc, Size.mask, Ea.addr, Ea.offset, Regs.get, Regs.set,
    full_mask, full_bits]

theorem branch_effect (u : Cpu) (live : u.ms = none)
    (target : canonical (u.rip + 2 + 14) = true) :
    step (wrap 10).opcode u = branches u := by
  change step ⟨.jcc .e 14, 2⟩ u = _
  rw [step_jcc .e 14 live (fun _ => target)]
  rfl

theorem clear_effect (u : Cpu) (live : u.ms = none) :
    step (wrap 11).opcode u = clearSocket u := by
  change step ⟨.mov .q (.mem {base := some .rbx}) (.imm (-1)), 7⟩ u = _
  simp [step, Cpu.stopped, live, Cpu.setRip, Cpu.readOperand, Cpu.writeOperand,
    wellFormed2, Operand.isMem, Cpu.writeMem, Ea.addr, Ea.offset, Regs.get,
    Value.trunc, Size.mask, clearSocket, closed]

theorem fd_effect (u : Cpu) (live : u.ms = none) :
    step (wrap 12).opcode u = fdArg u := by
  change step ⟨.mov .d (.reg .rdi) (.reg .rax), 2⟩ u = _
  rw [step_mov_reg_reg .d .rdi .rax live]
  simp [fdArg, Cpu.getReg, Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask,
    full_mask, full_bits, BitVec.and_assoc]

theorem flagsClosed (u : Cpu) :
    (testedSocket (loadSocket u)).flags.zf = (u.mem.readSize .q u.regs.rbx == closed) := by
  simp only [testedSocket, loadSocket, Flags.sub, Flags.fromResult, Flags.subResult,
    Value.isZero, Value.trunc, Size.mask, full_mask, full_bits]
  apply Bool.eq_iff_iff.mpr
  simp [beq_iff_eq, BitVec.sub_eq_iff_eq_add, full_bits]

def compared (u : Cpu) : Cpu := testedSocket (loadSocket (contextArg u))

def branchTrace (u : Cpu) : List Observation :=
  [observe u (wrap 7).opcode,
   observe (contextArg u) (wrap 8).opcode,
   observe (loadSocket (contextArg u)) (wrap 9).opcode,
   observe (compared u) (wrap 10).opcode]

theorem executeBranch {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {regs : Registers} {c : Completion} {s u : Cpu} (entry : Entry g loader owned table s)
    (live : u.ms = none) (stable : Stable s u.mem) (pc : u.rip = s.rip + 14) :
    Prefix s.rip (continuation s) loader regs c u (branchTrace u) (branches (compared u)) := by
  have pc7 : u.rip = (wrap 7).address s.rip := pc
  have pc8 : (contextArg u).rip = (wrap 8).address s.rip := by
    change u.rip + 3 = s.rip + 17
    rw [pc, BitVec.add_assoc]
    rfl
  have pc9 : (loadSocket (contextArg u)).rip = (wrap 9).address s.rip := by
    change (contextArg u).rip + 3 = s.rip + 20
    rw [pc8]
    change s.rip + 17 + 3 = s.rip + 20
    rw [BitVec.add_assoc]
    rfl
  have pc10 : (compared u).rip = (wrap 10).address s.rip := by
    change (loadSocket (contextArg u)).rip + 4 = s.rip + 24
    rw [pc9]
    change s.rip + 20 + 4 = s.rip + 24
    rw [BitVec.add_assoc]
    rfl
  have target : (compared u).rip + 2 + 14 = (wrap 14).address s.rip := by
    rw [pc10]
    change s.rip + 24 + 2 + 14 = s.rip + 40
    rw [BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have canonicalTarget : canonical ((compared u).rip + 2 + 14) = true := by
    rw [target]
    exact (entry.execGrant _ ((wrap 14).region s.rip) ((wrap 14).address s.rip) (site_contains entry (wrap 14))).1
  have a := executeSite (regs := regs) (c := c) entry (wrap 7) live stable pc7 (context_effect u live)
  have b := executeSite (regs := regs) (c := c) (u := contextArg u) entry (wrap 8) live stable pc8 (socket_effect (contextArg u) live)
  have d := executeSite (regs := regs) (c := c) (u := loadSocket (contextArg u)) entry (wrap 9) live stable pc9 (test_effect (loadSocket (contextArg u)) live)
  have e := executeSite (regs := regs) (c := c) (u := compared u) entry (wrap 10) live stable pc10 (branch_effect (compared u) live canonicalTarget)
  exact a.append (b.append (d.append e))

end Discv5.ShellClose.X86_64.MacOS
