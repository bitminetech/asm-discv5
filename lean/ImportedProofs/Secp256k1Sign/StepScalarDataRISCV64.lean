import ImportedProofs.Secp256k1Sign.StepVisitCostRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Zero.ARM64 (Within)
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : CPU}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Discv5.LogDistance.RISCV64 (Site)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}


theorem cursorData_append (xs ys : List Operation) (s : CPU) :
    cursorData (xs ++ ys) s = cursorData xs s ++ cursorData ys (execute xs s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih =>
    rw [List.cons_append,cursorData,ih,cursorData,List.cons_append]
    rfl

theorem scratch_data (s : CPU) :
    cursorData (scratchTest.map ordinary) s = [[Access.read (s.reg 20+0) .double],[],[]] := by
  rfl

theorem next_data (s : CPU) :
    cursorData (nextCode.map ordinary) s = [[Access.read (s.reg 22+0) .double],[],[],[]] := by
  rfl

theorem range_data (s : CPU) :
    cursorData (rangeCode.map ordinary) s = [[Access.read ((s.reg 19) + 8) .double],[],[Access.read ((s.reg 19) + 16) .double],[],[]] := by
  have eq : ((rangeCode.take 2).foldl (fun t i => i.step t) s).reg 19 = s.reg 19 := by
    simp (config := {decide := true}) [rangeCode,Instruction.step,CPU.advance,CPU.put,CPU.reg]
  calc
    _ = [[Access.read (s.reg 19+8) .double],[],
      [Access.read (((rangeCode.take 2).foldl (fun t i => i.step t) s).reg 19 + 16) .double],[],[]] := rfl
    _ = _ := by rw [eq]

theorem capacity_data (s : CPU) :
    cursorData (fixedCode.map ordinary) s = [[],[Access.read ((s.reg 21+0)) .double],[],[],[]] := by
  have eq : ((fixedCode.take 1).foldl (fun t i => i.step t) s).reg 21 = s.reg 21 := by
    simp (config := {decide := true}) [fixedCode,Instruction.step,CPU.advance,CPU.put,CPU.reg]
  calc
    _ = [[],[Access.read (((fixedCode.take 1).foldl (fun t i => i.step t) s).reg 21 + 0) .double],[],[],[]] := rfl
    _ = _ := by rw [eq]

end Discv5.Step.RISCV64
