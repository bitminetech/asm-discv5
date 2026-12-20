import ImportedProofs.Secp256k1Sign.RecordChangeSelectRISCV64

namespace Discv5.RecordChange.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxRecDepth 40000
set_option maxHeartbeats 3600000

def exitOps : List Instruction :=
  (savedRegs.map fun (reg, i) => ⟨.load .double reg 2 (BitVec.ofNat 64 (i * 8)), 2⟩) ++
    [⟨.addi 2 2 112,2⟩,⟨.ret,2⟩]

theorem exit_ops :
    (sites.drop 54).map (fun site => aesInstruction (site.encoding.width,site.instr)) =
      exitOps.map (some ∘ ordinary) := by
  rfl

def exitState (s : CPU) : CPU := exitOps.foldl (fun state op => op.step state) s

structure Returned (before after : CPU) : Prop where
  pc : after.pc = before.mem.read64 (before.reg 2) &&& ~~~(1#64)
  stack : after.reg 2 = before.reg 2 + 112#64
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

def restoreArgs : List Instruction :=
  [⟨.addi 10 18 496,4⟩,⟨.add 11 0 19,2⟩,⟨.addi 12 0 1544,4⟩]

theorem tail_decoded :
    [30,41,44,46,50,51,52].map (fun j => sites[j]?.bind
      fun i => aesInstruction (i.encoding.width,i.instr)) =
    (([⟨.jump 20,2⟩,⟨.add 10 0 18,2⟩,⟨.add 10 0 26,2⟩,⟨.jump 26,2⟩] : List Instruction) ++
      restoreArgs).map (some ∘ ordinary) := by decide +kernel

theorem skip (s : CPU) (off : Addr) :
    (⟨.jump off,2⟩ : Instruction).step s = {s with pc := s.pc + off} := rfl

theorem restore_args (s : CPU) :
    let t := applyArgs restoreArgs s
    t.pc = s.pc + 10 ∧ t.mem = s.mem ∧ t.reg 2 = s.reg 2 ∧ t.reg 10 = s.reg 18 + 496 ∧
    t.reg 11 = s.reg 19 ∧ t.reg 12 = 1544 := by
  simp (config := {decide := true}) [applyArgs,restoreArgs,Instruction.step,
    CPU.advance,CPU.reg,CPU.put,BitVec.add_assoc]

end Discv5.RecordChange.RISCV64
