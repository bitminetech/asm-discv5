import ImportedProofs.Secp256k1Sign.RecordChangeCodeRISCV64
import ImportedProofs.Secp256k1Sign.RecordLocalRISCV64

namespace Discv5.RecordChange.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

def savedRegs : List (Reg × Nat) :=
  [(1,0),(8,1),(9,2),(18,3),(19,4),(20,5),(21,6),(22,7),(23,8),(24,9),(25,10),(26,11),(27,12)]

def saves : List Instruction :=
  [⟨.addi 2 2 (-112),2⟩] ++
    (savedRegs.map fun (r,i) => ⟨.store .double r 2 (BitVec.ofNat 64 (i*8)),2⟩) ++
    [⟨.add 26 0 10,2⟩,⟨.add 9 0 11,2⟩,⟨.load .double 18 26 8,4⟩]

def arguments : List Instruction :=
  [⟨.addi 17 17 (-1272),4⟩,⟨.add 19 26 17,4⟩,⟨.add 10 0 19,2⟩,
    ⟨.addi 11 18 496,4⟩,⟨.addi 12 0 1544,4⟩]

def prepare : List Instruction := saves ++ (⟨.addi 17 0 12288,2⟩ :: arguments)

theorem supported : sites.all checkedOp = true := by decide +kernel

theorem open_decoded :
    (sites.take 23).map (fun site => aesInstruction (site.encoding.width,site.instr)) =
      prepare.map (some ∘ ordinary) := by decide +kernel

def openedState (s : CPU) := prepare.foldl (fun t i => i.step t) s

def frameSP (s : CPU) : Addr := s.reg 2 - 112

def saveFrame (s : CPU) :=
  savedRegs.foldl (fun mem (r,i) => Width.double.store mem
    (frameSP s + BitVec.ofNat 64 (i*8)) (s.reg r)) s.mem

structure Opened (s t : CPU) : Prop where
  pc : t.pc = s.pc + 56
  stack : t.reg 2 = frameSP s
  memory : t.mem = saveFrame s
  scratch : t.reg 26 = s.reg 10
  event : t.reg 9 = s.reg 11
  state : t.reg 18 = t.mem.read64 (s.reg 10 + 8)
  temporary : t.reg 19 = s.reg 10 + 11016
  dst : t.reg 10 = t.reg 19
  src : t.reg 11 = t.reg 18 + 496
  len : t.reg 12 = 1544

theorem open_frame (s : CPU) : Opened s (openedState s) := by
  constructor <;> simp (config := {decide := true})
    [openedState,prepare,Width.load,saves,arguments,savedRegs,Instruction.step,CPU.advance,CPU.put,CPU.reg,
      CPU.write,saveFrame,frameSP,BitVec.add_assoc,BitVec.sub_eq_add_neg]

end Discv5.RecordChange.RISCV64
