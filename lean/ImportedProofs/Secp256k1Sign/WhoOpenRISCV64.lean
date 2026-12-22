import ImportedProofs.Secp256k1Sign.WhoBlocksRISCV64
import ImportedProofs.Secp256k1Sign.RecordLocalRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

def savedRegs : List (Reg × Nat) :=
  [(1,0),(8,1),(9,2),(18,3),(19,4),(20,5),(21,6),(22,7),(23,8),(24,9),(25,10),(26,11),(27,12)]

def saves : List Instruction :=
  [⟨.addi 2 2 (-112),2⟩] ++
    (savedRegs.map fun (r,i) => ⟨.store .double r 2 (BitVec.ofNat 64 (i*8)),2⟩)

def arguments : List Instruction := [⟨.add 26 0 10,2⟩,⟨.addi 11 26 152,4⟩]

def prepare : List Instruction := saves ++ arguments

theorem supported (l : LinkLayout) : (sites l).all checkedOp = true := by cases l <;> decide +kernel

theorem open_decoded (l : LinkLayout) :
    (block l (.args .findRequest)).map (fun site => aesInstruction (site.encoding.width,site.instr)) =
      prepare.map (some ∘ ordinary)  := by cases l <;> rfl

def openedState (s : CPU) := prepare.foldl (fun t i => i.step t) s

def frameSP (s : CPU) : Addr := s.reg 2 - 112

def saveFrame (s : CPU) :=
  savedRegs.foldl (fun mem (r,i) => Width.double.store mem
    (frameSP s + BitVec.ofNat 64 (i*8)) (s.reg r)) s.mem

structure Opened (s t : CPU) : Prop where
  pc : t.pc = s.pc + 34
  stack : t.reg 2 = frameSP s
  memory : t.mem = saveFrame s
  scratch : t.reg 26 = s.reg 10
  context : t.reg 10 = s.reg 10
  needle : t.reg 11 = s.reg 10 + 152

theorem open_frame (s : CPU) : Opened s (openedState s) := by
  constructor <;> simp (config := {decide := true})
    [openedState,prepare,saves,arguments,savedRegs,Instruction.step,CPU.advance,CPU.put,CPU.reg,
      CPU.write,saveFrame,frameSP,BitVec.add_assoc,BitVec.sub_eq_add_neg]

end Discv5.OnWhoareyou.RISCV64
