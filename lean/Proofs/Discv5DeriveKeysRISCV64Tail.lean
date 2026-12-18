import Proofs.Discv5DeriveKeysRISCV64Publish

namespace Discv5.DeriveKeys.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LogDistance.RISCV64 (Site)

def checkStatus : Instruction := ⟨.branch .ne 10 0 224, 2⟩
def jumpSuccess : Instruction := ⟨.jump 4, 2⟩
def invalidStatus : Instruction := ⟨.addi 10 0 2, 2⟩

theorem status_ops (layout : LinkLayout) :
    (((sites layout).drop 30).take 1).map projectSite = [some checkStatus] ∧
    (((sites layout).drop 96).take 2).map projectSite = [some jumpSuccess, some invalidStatus] := by
  cases layout <;> decide +kernel

def statusRoute (s : CPU) : CPU :=
  if s.reg 10 = 0#64 then checkStatus.step s else invalidStatus.step (checkStatus.step s)

theorem branch_effect (s : CPU) :
    checkStatus.step s = if s.reg 10 = 0#64 then s.advance 2 else s.advance 224 := by
  simp [checkStatus, Instruction.step, Branch.taken, CPU.reg, CPU.advance]

theorem status_effect (s : CPU) :
    statusRoute s = if s.reg 10 = 0#64 then s.advance 2 else (s.advance 226).put 10 2 := by
  rw [statusRoute, branch_effect]
  split
  · rfl
  · simp (config := {decide := true}) [invalidStatus, Instruction.step, CPU.put, CPU.reg,
      CPU.advance, BitVec.add_assoc]

theorem jump_effect (s : CPU) : jumpSuccess.step s = s.advance 4 := rfl

def exitSuffix (layout : LinkLayout) : List Site := (sites layout).drop 98

def exitOps : List Instruction :=
  (savedRegs.zipIdx.map fun (reg, i) => ⟨.load .double reg 2 (BitVec.ofNat 64 (i * 8)), 2⟩) ++
    [⟨.addi 2 2 864, 4⟩, ⟨.ret, 2⟩]

theorem exit_ops (layout : LinkLayout) :
    (exitSuffix layout).map projectSite = exitOps.map some := by
  cases layout <;> decide +kernel

def exitState (s : CPU) : CPU := exitOps.foldl (fun state op => op.step state) s

structure Returned (before after : CPU) : Prop where
  pc : after.pc = before.mem.read64 (before.reg 2) &&& ~~~(1#64)
  stack : after.reg 2 = before.reg 2 + 864#64
  status : after.reg 10 = before.reg 10
  ra : after.reg 1 = before.mem.read64 (before.reg 2)
  s0 : after.reg 8 = before.mem.read64 (before.reg 2 + 8)
  s1 : after.reg 9 = before.mem.read64 (before.reg 2 + 16)
  s2 : after.reg 18 = before.mem.read64 (before.reg 2 + 24)
  s3 : after.reg 19 = before.mem.read64 (before.reg 2 + 32)
  s4 : after.reg 20 = before.mem.read64 (before.reg 2 + 40)
  s5 : after.reg 21 = before.mem.read64 (before.reg 2 + 48)
  s6 : after.reg 22 = before.mem.read64 (before.reg 2 + 56)
  s7 : after.reg 23 = before.mem.read64 (before.reg 2 + 64)
  s8 : after.reg 24 = before.mem.read64 (before.reg 2 + 72)
  s9 : after.reg 25 = before.mem.read64 (before.reg 2 + 80)
  s10 : after.reg 26 = before.mem.read64 (before.reg 2 + 88)
  s11 : after.reg 27 = before.mem.read64 (before.reg 2 + 96)
  gp : after.reg 3 = before.reg 3
  tp : after.reg 4 = before.reg 4
  memory : after.mem = before.mem

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
theorem exit_effect (s : CPU) : Returned s (exitState s) := by
  constructor <;> simp (config := {decide := true})
    [exitState, exitOps, savedRegs, Instruction.step, CPU.advance, CPU.put, CPU.reg, CPU.write,
      Width.load, BitVec.add_assoc]

end Discv5.DeriveKeys.RISCV64
