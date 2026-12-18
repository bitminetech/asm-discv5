import Proofs.Discv5DeriveKeysRISCV64Code
import ImportedProofs.Discv5ReseedRISCV64.ObservedLocal

namespace Discv5.DeriveKeys.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LogDistance.RISCV64 (Site Encoding)

def savedRegs : List Reg := [1, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

def prefixOps : List Instruction :=
  [⟨.addi 2 2 (-864), 4⟩] ++
    (savedRegs.zipIdx.map fun (reg, i) => ⟨.store .double reg 2 (BitVec.ofNat 64 (i * 8)), 2⟩) ++
    [⟨.add 9 0 10, 2⟩, ⟨.add 18 0 11, 2⟩, ⟨.add 19 0 12, 2⟩,
     ⟨.add 20 0 13, 2⟩, ⟨.add 21 0 14, 2⟩, ⟨.addi 6 2 112, 4⟩,
     ⟨.addi 5 0 33, 4⟩, ⟨.store .double 5 6 16, 4⟩,
     ⟨.addi 17 0 64, 4⟩, ⟨.store .double 17 6 0, 4⟩,
     ⟨.addi 17 0 24, 2⟩, ⟨.store .double 17 6 8, 4⟩,
     ⟨.add 10 0 18, 2⟩, ⟨.add 11 0 9, 2⟩, ⟨.addi 12 2 136, 2⟩]

def entryPrefix (layout : LinkLayout) := (sites layout).take 29

def projectSite (site : Site) : Option Instruction :=
  (scalarOp site.instr).map fun op => ⟨op, site.encoding.width⟩

theorem entry_ops (layout : LinkLayout) :
    (entryPrefix layout).map projectSite = prefixOps.map some := by
  cases layout <;> decide +kernel

def entryState (s : CPU) : CPU := prefixOps.foldl (fun state op => op.step state) s

def frameSP (s : CPU) : Addr := s.reg 2 - 864

def saveFrame (s : CPU) :=
  savedRegs.zipIdx.foldl
    (fun mem (r, i) => Width.double.store mem (frameSP s + BitVec.ofNat 64 (i * 8)) (s.reg r)) s.mem

def preparedMemory (s : CPU) :=
  let m := Width.double.store (saveFrame s) (frameSP s + 128) 33
  let m := Width.double.store m (frameSP s + 112) 64
  Width.double.store m (frameSP s + 120) 24

structure Entered (s t : CPU) : Prop where
  pc : t.pc = s.pc + 0x48
  stack : t.reg 2 = frameSP s
  key : t.reg 9 = s.reg 10
  peer : t.reg 18 = s.reg 11
  challenge : t.reg 19 = s.reg 12
  ids : t.reg 20 = s.reg 13
  output : t.reg 21 = s.reg 14
  publicKey : t.reg 10 = s.reg 11
  privateKey : t.reg 11 = s.reg 10
  shared : t.reg 12 = frameSP s + 136
  memory : t.mem = preparedMemory s

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
theorem entry_effect (s : CPU) : Entered s (entryState s) := by
  constructor <;> simp (config := {decide := true})
    [entryState, prefixOps, savedRegs, Instruction.step, CPU.advance, CPU.put, CPU.reg, CPU.write,
      preparedMemory, saveFrame, frameSP, BitVec.add_assoc, BitVec.sub_eq_add_neg]

end Discv5.DeriveKeys.RISCV64
