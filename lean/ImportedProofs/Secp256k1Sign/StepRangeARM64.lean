import ImportedProofs.Secp256k1Sign.StepScratchARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000

open Discv5.Baseline (Address)

def rangeCode : List Instr :=
  [.ldr .W64 .X64 false .x9 (.Offset .x21 8),
   .addSubShift .W64 .ADD (.gpr 24) .x21 .x9 .LSL 0,
   .ldr .W64 .X64 false .x9 (.Offset .x21 16),
   .addSubShift .W64 .ADD (.gpr 25) (.gpr 24) .x9 .LSL 0,
   .moveWide .W64 .MOVZ (.gpr 26) 0 0]

theorem range_decoded (l : LinkLayout) :
    ((instructions l).drop 17).take 5 = rangeCode := rfl

theorem plus (s : State) (d a b : Reg) :
    runDecoded [.addSubShift .W64 .ADD d a b .LSL 0] s =
      (s.writeReg64 d (s.readReg64 a + s.readReg64 b)).advancePC := by
  simp [runDecoded,execInstWithSvc,execAddSubShift,shiftVal,shift64,evalAddSub,State.readReg,
    State.writeReg,addWithCarry64_add]

def start (s : State) := s.readReg64 .x21 + s.mem.read64 (s.readReg64 .x21 + 8)
def count (s : State) := s.mem.read64 (s.readReg64 .x21 + 16)

structure Range (s t : State) : Prop where
  pc : t.pc = s.pc + 20
  live : t.status = s.status
  stack : t.sp = s.sp
  memory : t.mem = s.mem
  args : ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat < 24 →
      t.readReg64 (.gpr r) = s.readReg64 (.gpr r)
  cursor : t.readReg64 (.gpr 24) = start s
  stop : t.readReg64 (.gpr 25) = start s + count s
  total : t.readReg64 (.gpr 26) = 0

theorem range_effect (s : State) (offset : s.mem.canRead (s.readReg64 .x21 + 8) 8 = true)
    (size : s.mem.canRead (s.readReg64 .x21 + 16) 8 = true) :
    Range s (runDecoded rangeCode s) := by
  have load (u : State) (off : Address) (h : u.mem.canRead (u.readReg64 .x21 + off) 8 = true) :
      runDecoded [.ldr .W64 .X64 false .x9 (.Offset .x21 off)] u =
        (u.writeReg64 .x9 (u.mem.read64 (u.readReg64 .x21 + off))).advancePC :=
    read_word u 9 21 off (by decide) h
  unfold rangeCode
  rw [run_cons,load s 8 offset,run_cons,plus,run_cons,load _ 16,run_cons,plus,move_imm]
  · constructor
    case args =>
      intro r lo hi
      have h9 : r ≠ 9#5 := by bv_omega
      have h24 : r ≠ 24#5 := by bv_omega
      have h25 : r ≠ 25#5 := by bv_omega
      have h26 : r ≠ 26#5 := by bv_omega
      simp [State.advancePC,State.writeReg64,State.readReg64,RegFile.write,RegFile.read,h9,h24,h25,h26]
    all_goals simp (config := {decide := true}) [State.advancePC,State.writeReg64,State.readReg64,
      RegFile.write,RegFile.read,start,count,BitVec.add_assoc]
  · exact size

end Discv5.Step.ARM64
