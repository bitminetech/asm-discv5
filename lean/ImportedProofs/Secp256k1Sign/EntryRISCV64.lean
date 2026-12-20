import ImportedProofs.Secp256k1Sign.StatusRISCV64

namespace Discv5.IDSign.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LogDistance.RISCV64 (Site Encoding)

def savedRegs : List (Reg × Nat) :=
  [(1,0), (8,1), (9,2), (18,3), (19,4), (20,5), (21,6), (22,7), (23,8), (26,11), (27,12)]

def prefixOps : List Instruction :=
  [⟨.addi 2 2 (-304), 2⟩] ++
    (savedRegs.map fun (reg, i) => ⟨.store .double reg 2 (BitVec.ofNat 64 (i * 8)), 2⟩) ++
    [⟨.add 9 0 10, 2⟩, ⟨.add 19 0 11, 2⟩, ⟨.add 20 0 12, 2⟩, ⟨.add 21 0 13, 2⟩, ⟨.add 22 0 14, 2⟩]

theorem entry_ops (layout : LinkLayout) :
    ((sites layout).take 17).map project = prefixOps.map some := by
  cases layout <;> decide +kernel

def entryState (s : CPU) : CPU := prefixOps.foldl (fun state op => op.step state) s

def frameSP (s : CPU) : Addr := s.reg 2 - 304

def saveFrame (s : CPU) :=
  savedRegs.foldl
    (fun mem (r, i) => Width.double.store mem (frameSP s + BitVec.ofNat 64 (i * 8)) (s.reg r)) s.mem

structure Entered (s t : CPU) : Prop where
  pc : t.pc = s.pc + 0x22
  stack : t.reg 2 = frameSP s
  key : t.reg 9 = s.reg 10
  challenge : t.reg 19 = s.reg 11
  ephemeral : t.reg 20 = s.reg 12
  destination : t.reg 21 = s.reg 13
  output : t.reg 22 = s.reg 14
  memory : t.mem = saveFrame s

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
theorem entry_effect (s : CPU) : Entered s (entryState s) := by
  constructor <;> simp (config := {decide := true})
    [entryState, prefixOps, savedRegs, Instruction.step, CPU.advance, CPU.put, CPU.reg, CPU.write,
      saveFrame, frameSP, BitVec.add_assoc, BitVec.sub_eq_add_neg]

end Discv5.IDSign.RISCV64
