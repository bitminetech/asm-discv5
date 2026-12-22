import ImportedProofs.Secp256k1Sign.StepVisitCostARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Zero.ARM64 (Within)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : State}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.HMACSHA256.ARM64 (decodedEvents)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}


theorem cursorData_append (xs ys : List Instr) (s : State) :
    cursorData (xs ++ ys) s = cursorData xs s ++ cursorData ys (runDecoded xs s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih =>
    rw [List.cons_append,cursorData,ih,cursorData,List.cons_append]
    rfl

theorem scratch_data (s : State) :
    cursorData scratchTest s = [[⟨false,s.readReg64 (.gpr 22)+0,8⟩],[],[],[]] := by
  rfl

theorem next_data (s : State) :
    cursorData nextCode s = [[⟨false,position s+0,8⟩],[],[],[]] := by
  rfl

theorem range_data (s : State) :
    cursorData rangeCode s = [[⟨false,(s.readReg64 .x21) + 8,8⟩],[],[⟨false,(s.readReg64 .x21) + 16,8⟩],[],[]] := by
  have eq : (runDecoded (rangeCode.take 2) s).readReg64 .x21 = s.readReg64 .x21 := by
    simp (config := {decide := true}) [rangeCode,runDecoded,execInstWithSvc,execLdr,
      checkAddrSPAligned,evalAddrMode,State.advancePC,State.readReg64,RegFile.read]
    split_ifs <;> rfl
  calc
    cursorData rangeCode s = [[⟨false,s.readReg64 .x21 + 8,8⟩],[],[⟨false,(runDecoded (rangeCode.take 2) s).readReg64 .x21 + 16,8⟩],[],[]] := rfl
    _ = _ := by rw [eq]

theorem capacity_data (s : State) :
    cursorData headerCode s = [[],[⟨false,(s.readReg64 (.gpr 23))+0,8⟩],[],[]] := by
  rfl

end Discv5.Step.ARM64
