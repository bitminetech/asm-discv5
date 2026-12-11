import ImportedProofs.Discv5ReseedRISCV64.ObservedSegments

namespace Discv5.Reseed.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LoadBE.RISCV64 (Site)

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

def localDataCount : Op → Nat
  | .load .. | .store .. => 1
  | _ => 0

theorem localDataCount_eq (op : Op) (s : CPU) : localDataCount op = (op.accesses s).length := by
  cases op <;> rfl

def insertLocalFetches (base : Addr) : List Site → List Access → List Access
  | [], _ => []
  | site :: tail, data =>
    match projectedInstruction site with
    | none => []
    | some i =>
      let n := localDataCount i.op
      fetchGranules (base + BitVec.ofNat 64 site.offset) i.bytes ++
        data.take n ++ insertLocalFetches base tail (data.drop n)

theorem LocalPath.observations {which : LinkedImage} {base : Addr} {s out : CPU} {code : List Site}
    (path : LocalPath which base s code out) :
    observeLocal s code = insertLocalFetches base code
      (dataTrace (code.filterMap projectedInstruction) s) := by
  induction path with
  | nil => rfl
  | @cons s out site tail op firstStep rest ih =>
    have project : projectedInstruction site = some ⟨op, site.encoding.width⟩ := by
      simp [projectedInstruction, firstStep.scalar]
    have selected : (site :: tail).filterMap projectedInstruction =
        (⟨op, site.encoding.width⟩ : Instruction) :: tail.filterMap projectedInstruction := by
      simp [project]
    simp only [observeLocal,insertLocalFetches,project,selected,dataTrace,
      firstStep.pc,localDataCount_eq op s,List.take_left,List.drop_left]
    exact congrArg (fun suffix => _ ++ _ ++ suffix) ih

theorem restore_data {s : CPU} :
    dataTrace (restoreSites.filterMap projectedInstruction) s =
      saveLocations.map (fun slot => Access.read (s.reg 2 + BitVec.ofNat 64 slot.2) .double) := by
  have parts : restoreSites.filterMap projectedInstruction =
      saveLocations.map restoreInstruction ++ [⟨.addi 2 2 208, 2⟩,⟨.ret,2⟩] := by decide +kernel
  rw [parts, dataTrace_append, stack_restore_trace _ _ restores_stack_not_written]
  rfl

end Discv5.Reseed.RISCV64
