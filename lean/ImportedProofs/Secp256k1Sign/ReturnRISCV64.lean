import ImportedProofs.Secp256k1Sign.LaunchRISCV64

namespace Discv5.IDSign.RISCV64
open Crypto.Secp256k1.Sign.RISCV64
open Discv5.Imported.Secp256k1Sign.Supplier (Writes status)

set_option maxHeartbeats 5000000
set_option maxRecDepth 26000
attribute [local irreducible] IDSign.reference Crypto.Secp256k1.Sign.reference

open Crypto.RISCV64

def exitOps : List Instruction :=
  (savedRegs.map fun (reg, i) => ⟨.load .double reg 2 (BitVec.ofNat 64 (i * 8)), 2⟩) ++
    [⟨.addi 2 2 304, 2⟩, ⟨.ret, 2⟩]

theorem exit_ops (layout : LinkLayout) :
    ((sites layout).drop 43).map project = exitOps.map some := by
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
  s8 : after.reg 24 = before.reg 24
  s9 : after.reg 25 = before.reg 25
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


theorem Resumed.returned {base start s x} {c : SailCall base} {out : CPU}
    (h : Resumed start s x c out) :
    Returned (translate out) (exitState (translate out)) ∧
    (exitState (translate out)).reg 2 = s.reg 2 + 304#64 ∧
    (exitState (translate out)).reg 10 = BitVec.ofNat 64 (status (reference x)) ∧
    Writes c.cpu.mem (exitState (translate out)).mem (s.reg 22) (out.reg 10) (reference x) := by
  have e := exit_effect (translate out)
  refine ⟨e,?_,e.status.trans h.result,?_⟩
  · rw [e.stack,h.stack]
  · rw [e.memory]
    exact h.written

end Discv5.IDSign.RISCV64
