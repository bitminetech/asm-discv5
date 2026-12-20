import ImportedProofs.Secp256k1Sign.RecordChangeOpenRISCV64
import ImportedProofs.Secp256k1Sign.RecordBranchRISCV64

namespace Discv5.RecordChange.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

def kind (s : CPU) := s.mem.read64 (s.reg 9 + 8)
def selectEvent : List Instruction :=
  [⟨.load .double 5 9 8,4⟩,⟨.addi 17 0 4,2⟩,⟨.branch .ne 5 17 16,4⟩]
def endpointArgs : List Instruction := [⟨.add 10 0 18,2⟩,⟨.addi 11 9 16,4⟩]
def entryArgs : List Instruction :=
  [⟨.add 10 0 18,2⟩,⟨.addi 11 9 24,4⟩,⟨.load .double 12 9 16,2⟩,
   ⟨.addi 13 9 48,4⟩,⟨.load .double 14 9 40,2⟩]

theorem select_decoded :
    ((sites.drop 24).take 3).map (fun i => aesInstruction (i.encoding.width,i.instr)) =
      selectEvent.map (some ∘ ordinary) ∧
    ((sites.drop 27).take 2).map (fun i => aesInstruction (i.encoding.width,i.instr)) =
      endpointArgs.map (some ∘ ordinary) ∧
    ((sites.drop 31).take 5).map (fun i => aesInstruction (i.encoding.width,i.instr)) =
      entryArgs.map (some ∘ ordinary) := by decide +kernel

def applyArgs (ops : List Instruction) (s : CPU) := ops.foldl (fun q i => i.step q) s

theorem dispatch_effect (s : CPU) (base : Addr) (pc : s.pc = base + 60) :
    let t := applyArgs selectEvent s
    t.pc = base + (if kind s = 4#64 then 70 else 82) ∧ t.mem = s.mem ∧
    t.reg 2 = s.reg 2 ∧ t.reg 9 = s.reg 9 ∧ t.reg 18 = s.reg 18 ∧
    t.reg 19 = s.reg 19 ∧ t.reg 26 = s.reg 26 := by
  simp (config := {decide := true}) [applyArgs,selectEvent,kind,Instruction.step,Branch.taken,
    Width.load,CPU.advance,CPU.reg,CPU.put,pc,BitVec.add_assoc]
  split <;> simp_all

theorem endpoint_args (s : CPU) :
    let t := applyArgs endpointArgs s
    t.pc = s.pc + 6 ∧ t.mem = s.mem ∧ t.reg 2 = s.reg 2 ∧
    t.reg 10 = s.reg 18 ∧ t.reg 11 = s.reg 9 + 16 := by
  simp (config := {decide := true}) [applyArgs,endpointArgs,Instruction.step,
    CPU.advance,CPU.reg,CPU.put,BitVec.add_assoc]

theorem entry_args (s : CPU) :
    let t := applyArgs entryArgs s
    t.pc = s.pc + 14 ∧ t.mem = s.mem ∧ t.reg 2 = s.reg 2 ∧
    t.reg 10 = s.reg 18 ∧ t.reg 11 = s.reg 9 + 24 ∧
    t.reg 12 = s.mem.read64 (s.reg 9 + 16) ∧ t.reg 13 = s.reg 9 + 48 ∧
    t.reg 14 = s.mem.read64 (s.reg 9 + 40) := by
  simp (config := {decide := true}) [applyArgs,entryArgs,Instruction.step,Width.load,
    CPU.advance,CPU.reg,CPU.put,BitVec.add_assoc]

end Discv5.RecordChange.RISCV64
