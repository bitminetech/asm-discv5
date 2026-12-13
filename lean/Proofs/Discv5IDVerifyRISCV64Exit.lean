import Proofs.Discv5IDVerifyRISCV64Entry

namespace Discv5.IDVerify.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LogDistance.RISCV64 (Site)

def checkStatus : Instruction := ⟨.branch .eq 10 0 4, 2⟩

def invalidStatus : Instruction := ⟨.addi 10 0 2, 2⟩

theorem status_ops (layout : LinkLayout) :
    (((sites layout).drop 44).take 2).map projectSite = [some checkStatus, some invalidStatus] := by
  cases layout <;> decide +kernel

def statusExit (s : CPU) : CPU :=
  if s.reg 10 = 0#64 then checkStatus.step s else invalidStatus.step (checkStatus.step s)

theorem branch_effect (s : CPU) :
    checkStatus.step s = if s.reg 10 = 0#64 then s.advance 4 else s.advance 2 := by
  simp [checkStatus, Instruction.step, Branch.taken, CPU.reg, CPU.advance]

theorem status_effect (s : CPU) :
    statusExit s = { (s.advance 4).put 10 (if s.reg 10 = 0#64 then 0#64 else 2#64) with mem := s.mem } := by
  rw [statusExit, branch_effect]
  by_cases accepted : s.reg 10 = 0#64
  · simp only [accepted, if_true]
    have keep (t : CPU) : t.put 10 (t.reg 10) = t := by
      cases t
      simp [CPU.put, CPU.reg, Vector.set_getElem_self]
    have keepWord : (s.advance 4).reg 10 = 0#64 := accepted
    rw [← keepWord, keep]
    rfl
  · simp only [accepted, if_false]
    simp (config := {decide := true}) [invalidStatus, Instruction.step, CPU.put, CPU.reg,
      CPU.advance, BitVec.add_assoc]

def exitSuffix (layout : LinkLayout) : List Site := (sites layout).drop 46

def exitOps : List Instruction :=
  (savedRegs.zipIdx.map fun (reg, i) => ⟨.load .double reg 2 (BitVec.ofNat 64 (i * 8)), 2⟩) ++
    [⟨.addi 2 2 304, 2⟩, ⟨.ret, 2⟩]

theorem exit_ops (layout : LinkLayout) :
    (exitSuffix layout).map projectSite = exitOps.map some := by
  cases layout <;> decide +kernel

def exitState (s : CPU) : CPU := exitOps.foldl (fun state op => op.step state) s

structure Returned (before after : CPU) : Prop where
  pc : after.pc = before.mem.read64 (before.reg 2) &&& ~~~(1#64)
  stack : after.reg 2 = before.reg 2 + 304#64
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

end Discv5.IDVerify.RISCV64
