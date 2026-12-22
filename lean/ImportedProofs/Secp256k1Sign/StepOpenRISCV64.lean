import ImportedProofs.Secp256k1Sign.StepBudgetRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000

def savedRegs : List (Reg × Nat) :=
  [(1,0),(8,1),(9,2),(18,3),(19,4),(20,5),(21,6),(22,7),(23,8),(24,9),(25,10),(26,11),(27,12)]

def saves : List Instruction :=
  [⟨.addi 2 2 (-112),2⟩] ++
    (savedRegs.map fun (r,i) => ⟨.store .double r 2 (BitVec.ofNat 64 (i*8)),2⟩)

def arguments : List Instruction :=
  [⟨.add 9 0 10,2⟩,⟨.add 18 0 11,2⟩,⟨.add 19 0 12,2⟩,⟨.add 20 0 13,2⟩,
   ⟨.add 21 0 14,2⟩,⟨.addi 10 0 1,2⟩]

def prepare := saves ++ arguments

theorem open_decoded (l : LinkLayout) :
    ((sites l).take 20).map (fun i => aesInstruction (i.encoding.width,i.instr)) =
      prepare.map (some ∘ ordinary) := by cases l <;> decide +kernel

def openedState (s : CPU) := prepare.foldl (fun t i => i.step t) s

def frameSP (s : CPU) : Addr := s.reg 2 - 112

def saveFrame (s : CPU) :=
  savedRegs.foldl (fun mem (r,i) => Width.double.store mem
    (frameSP s + BitVec.ofNat 64 (i*8)) (s.reg r)) s.mem

structure Opened (s t : CPU) : Prop where
  pc : t.pc = s.pc + 40
  stack : t.reg 2 = frameSP s
  memory : t.mem = saveFrame s
  node : t.reg 9 = s.reg 10
  tick : t.reg 18 = s.reg 11
  events : t.reg 19 = s.reg 12
  scratch : t.reg 20 = s.reg 13
  actions : t.reg 21 = s.reg 14
  short : t.reg 10 = 1

theorem open_frame (s : CPU) : Opened s (openedState s) := by
  constructor <;> simp (config := {decide := true})
    [openedState,prepare,saves,arguments,savedRegs,Instruction.step,CPU.advance,CPU.put,CPU.reg,
      CPU.write,saveFrame,frameSP,BitVec.add_assoc,BitVec.sub_eq_add_neg]


end Discv5.Step.RISCV64
