import ImportedProofs.Secp256k1Sign.StepShellRunRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000

def packetCap : List Instruction :=
  [⟨.load .double 28 22 48,4⟩,
   ⟨.addi 17 0 1280,4⟩,
   ⟨.branch .ltu 17 28 398,4⟩]

def packetFit : List Instruction :=
  [⟨.addi 29 6 (-56),4⟩,
   ⟨.branch .ltu 29 28 390,4⟩]

def packetV4 : List Instruction :=
  [⟨.load .double 28 22 24,4⟩,
   ⟨.addi 17 0 4,2⟩,
   ⟨.branch .eq 28 17 198,4⟩]

def packetV6 : List Instruction :=
  [⟨.addi 17 0 6,2⟩,
   ⟨.branch .eq 28 17 192,4⟩]

def rejectFamily : List Instruction :=
  [⟨.jump 370,2⟩]

def nodeFit : List Instruction :=
  [⟨.load .double 28 22 16,4⟩,
   ⟨.addi 29 6 (-24),4⟩,
   ⟨.branch .ltu 29 28 348,4⟩]

def nodeDone : List Instruction :=
  [⟨.jump 162,2⟩]

def endpointV4 : List Instruction :=
  [⟨.load .double 28 22 24,4⟩,
   ⟨.addi 17 0 4,2⟩,
   ⟨.branch .eq 28 17 10,4⟩]

def endpointV6 : List Instruction :=
  [⟨.addi 17 0 6,2⟩,
   ⟨.branch .ne 28 17 300,4⟩]

def portFit : List Instruction :=
  [⟨.load .double 28 22 16,4⟩,
   ⟨.addi 17 0 65536,2⟩,
   ⟨.branch .geu 28 17 290,4⟩]

def endpointDone : List Instruction :=
  [⟨.jump 104,2⟩]

def keyEmpty : List Instruction :=
  [⟨.load .double 28 22 16,4⟩,
   ⟨.branch .eq 28 0 266,4⟩]

def keyCap : List Instruction :=
  [⟨.addi 17 0 16,2⟩,
   ⟨.branch .ltu 17 28 260,4⟩]

def valueCap : List Instruction :=
  [⟨.load .double 29 22 40,4⟩,
   ⟨.addi 17 0 64,4⟩,
   ⟨.branch .ltu 17 29 248,4⟩]

def valueFit : List Instruction :=
  [⟨.addi 30 6 (-48),4⟩,
   ⟨.branch .ltu 30 29 240,4⟩]

def keySetup : List Instruction :=
  [⟨.addi 10 22 24,4⟩,
   ⟨.add 11 0 28,2⟩]

theorem packetCap_decoded (l : LinkLayout) :
    (((sites l).drop 44).take 3).map (fun i => (i.offset,aesInstruction (i.encoding.width,i.instr))) =
      [124,128,132].zip (packetCap.map (some ∘ ordinary)) := by cases l <;> decide +kernel

theorem packetFit_decoded (l : LinkLayout) :
    (((sites l).drop 47).take 2).map (fun i => (i.offset,aesInstruction (i.encoding.width,i.instr))) =
      [136,140].zip (packetFit.map (some ∘ ordinary)) := by cases l <;> decide +kernel

theorem packetV4_decoded (l : LinkLayout) :
    (((sites l).drop 49).take 3).map (fun i => (i.offset,aesInstruction (i.encoding.width,i.instr))) =
      [144,148,150].zip (packetV4.map (some ∘ ordinary)) := by cases l <;> decide +kernel

theorem packetV6_decoded (l : LinkLayout) :
    (((sites l).drop 52).take 2).map (fun i => (i.offset,aesInstruction (i.encoding.width,i.instr))) =
      [154,156].zip (packetV6.map (some ∘ ordinary)) := by cases l <;> decide +kernel

theorem rejectFamily_decoded (l : LinkLayout) :
    (((sites l).drop 54).take 1).map (fun i => (i.offset,aesInstruction (i.encoding.width,i.instr))) =
      [160].zip (rejectFamily.map (some ∘ ordinary)) := by cases l <;> decide +kernel

theorem nodeFit_decoded (l : LinkLayout) :
    (((sites l).drop 59).take 3).map (fun i => (i.offset,aesInstruction (i.encoding.width,i.instr))) =
      [174,178,182].zip (nodeFit.map (some ∘ ordinary)) := by cases l <;> decide +kernel

theorem nodeDone_decoded (l : LinkLayout) :
    (((sites l).drop 62).take 1).map (fun i => (i.offset,aesInstruction (i.encoding.width,i.instr))) =
      [186].zip (nodeDone.map (some ∘ ordinary)) := by cases l <;> decide +kernel

theorem endpointV4_decoded (l : LinkLayout) :
    (((sites l).drop 72).take 3).map (fun i => (i.offset,aesInstruction (i.encoding.width,i.instr))) =
      [218,222,224].zip (endpointV4.map (some ∘ ordinary)) := by cases l <;> decide +kernel

theorem endpointV6_decoded (l : LinkLayout) :
    (((sites l).drop 75).take 2).map (fun i => (i.offset,aesInstruction (i.encoding.width,i.instr))) =
      [228,230].zip (endpointV6.map (some ∘ ordinary)) := by cases l <;> decide +kernel

theorem portFit_decoded (l : LinkLayout) :
    (((sites l).drop 77).take 3).map (fun i => (i.offset,aesInstruction (i.encoding.width,i.instr))) =
      [234,238,240].zip (portFit.map (some ∘ ordinary)) := by cases l <;> decide +kernel

theorem endpointDone_decoded (l : LinkLayout) :
    (((sites l).drop 80).take 1).map (fun i => (i.offset,aesInstruction (i.encoding.width,i.instr))) =
      [244].zip (endpointDone.map (some ∘ ordinary)) := by cases l <;> decide +kernel

theorem keyEmpty_decoded (l : LinkLayout) :
    (((sites l).drop 85).take 2).map (fun i => (i.offset,aesInstruction (i.encoding.width,i.instr))) =
      [260,264].zip (keyEmpty.map (some ∘ ordinary)) := by cases l <;> decide +kernel

theorem keyCap_decoded (l : LinkLayout) :
    (((sites l).drop 87).take 2).map (fun i => (i.offset,aesInstruction (i.encoding.width,i.instr))) =
      [268,270].zip (keyCap.map (some ∘ ordinary)) := by cases l <;> decide +kernel

theorem valueCap_decoded (l : LinkLayout) :
    (((sites l).drop 89).take 3).map (fun i => (i.offset,aesInstruction (i.encoding.width,i.instr))) =
      [274,278,282].zip (valueCap.map (some ∘ ordinary)) := by cases l <;> decide +kernel

theorem valueFit_decoded (l : LinkLayout) :
    (((sites l).drop 92).take 2).map (fun i => (i.offset,aesInstruction (i.encoding.width,i.instr))) =
      [286,290].zip (valueFit.map (some ∘ ordinary)) := by cases l <;> decide +kernel

theorem keySetup_decoded (l : LinkLayout) :
    (((sites l).drop 94).take 2).map (fun i => (i.offset,aesInstruction (i.encoding.width,i.instr))) =
      [294,298].zip (keySetup.map (some ∘ ordinary)) := by cases l <;> decide +kernel

end Discv5.Step.RISCV64
