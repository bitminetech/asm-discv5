import ImportedProofs.Secp256k1Sign.RecordCallRISCV64

namespace Discv5.RecordBuild.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LogDistance.RISCV64 (Site Encoding)

def savedRegs : List (Reg × Nat) :=
  [(1,0), (8,1), (9,2), (18,3), (19,4), (20,5), (21,6), (22,7), (23,8), (26,11), (27,12)]

def afterLui (s : CPU) : CPU := (s.advance 2).put 5 (-4096)

def prefixOps : List Instruction :=
  [⟨.addi 5 5 1872,4⟩,⟨.add 2 2 5,2⟩] ++
    (savedRegs.map fun (reg, i) => ⟨.store .double reg 2 (BitVec.ofNat 64 (i * 8)), 2⟩) ++
    [⟨.add 9 0 10,2⟩,⟨.addi 10 2 112,2⟩,⟨.load .double 11 9 104,2⟩]

def project (site : Site) : Option Instruction :=
  (scalar site.scalar).map fun op => ⟨op,site.encoding.width⟩

theorem entry_ops (layout : LinkLayout) :
    (((sites layout).drop 1).take 16).map project = prefixOps.map some := by
  cases layout <;> decide +kernel

def openedState (s : CPU) : CPU := prefixOps.foldl (fun state op => op.step state) (afterLui s)

def frameSP (s : CPU) : Addr := s.reg 2 - 2224

def saveFrame (s : CPU) :=
  savedRegs.foldl
    (fun mem (r, i) => Width.double.store mem (frameSP s + BitVec.ofNat 64 (i * 8)) (s.reg r)) s.mem

structure Entered (s t : CPU) : Prop where
  pc : t.pc = s.pc + 0x24
  stack : t.reg 2 = frameSP s
  state : t.reg 9 = s.reg 10
  payload : t.reg 10 = frameSP s + 112
  sequence : t.reg 11 = t.mem.read64 (s.reg 10 + 104)
  memory : t.mem = saveFrame s

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
theorem entry_effect (s : CPU) : Entered s (openedState s) := by
  constructor <;> simp (config := {decide := true})
    [openedState, afterLui, Width.load, prefixOps, savedRegs, Instruction.step, CPU.advance, CPU.put, CPU.reg, CPU.write,
      saveFrame, frameSP, BitVec.add_assoc, BitVec.sub_eq_add_neg]

end Discv5.RecordBuild.RISCV64
