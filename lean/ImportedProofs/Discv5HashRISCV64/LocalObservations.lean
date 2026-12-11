import ImportedProofs.Discv5HashRISCV64.FinishLogical
import ImportedProofs.Discv5ReseedRISCV64.PublicLocal

namespace Discv5.Hash.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site)
set_option maxHeartbeats 3000000
set_option maxRecDepth 1000000

def mergeLocalObservations (base : Addr) : List Site → List Access → List Access
  | [], _ => []
  | site :: tail, data =>
    match scalarOp site.instr with
    | none => []
    | some op =>
      let n := Discv5.Reseed.RISCV64.localDataCount op
      fetchGranules (base + BitVec.ofNat 64 site.offset) site.encoding.width ++
        data.take n ++ mergeLocalObservations base tail (data.drop n)

theorem LogicalLocalPath.observations {linked : LinkedImage} {base : Addr} {s out : CPU} {block : List Site}
    (path : LogicalLocalPath linked base s block out) :
    wrapperObservations s block = mergeLocalObservations base block
      (Discv5.Reseed.RISCV64.dataTrace (block.filterMap projectedInstruction) s) := by
  induction path with
  | nil => rfl
  | @cons s out site tail op first rest ih =>
    have selected : (site :: tail).filterMap projectedInstruction =
        (⟨op,site.encoding.width⟩ : Instruction) :: tail.filterMap projectedInstruction := by
      simp [projectedInstruction,first.projection]
    simp only [wrapperObservations, mergeLocalObservations,first.projection,selected,Discv5.Reseed.RISCV64.dataTrace,
      first.atPC,localDataCount_eq op s,List.take_left,List.drop_left]
    exact congrArg (fun suffix => _ ++ _ ++ suffix) ih

def entryObservation (linked : LinkedImage) (s : CPU) : List Access :=
  mergeLocalObservations (wrappedAddress linked) (prefixBlock linked) (prefixWrites s)

def argsObservation (linked : LinkedImage) : List Access :=
  mergeLocalObservations (wrappedAddress linked) (digestArgsBlock linked) []

def selectorObservation (linked : LinkedImage) : List Access :=
  fetchGranules (wrappedAddress linked + 58#64) 4

def linkObservation (linked : LinkedImage) (kind : Target) : List Access :=
  fetchGranules (callPC linked kind) 4

def resumeObservation (linked : LinkedImage) (kind : Target) : List Access :=
  match kind with
  | .sha => fetchGranules (resumePC linked .sha) 2
  | .keccak | .copy => []

def restoreObservation (linked : LinkedImage) (s : CPU) : List Access :=
  mergeLocalObservations (wrappedAddress linked) ((endBlock linked).take 14)
    (saveLocations.map (fun slot => Access.read (wrapperFrame s + BitVec.ofNat 64 slot.2) .double))

def retObservation (linked : LinkedImage) : List Access :=
  fetchGranules (wrappedAddress linked + 100#64) 2

theorem prefix_observation {linked : LinkedImage} {s : CPU}
    (path : LogicalLocalPath linked (wrappedAddress linked) s (prefixBlock linked) (prefixState linked s)) :
    wrapperObservations s (prefixBlock linked) = entryObservation linked s := by
  rw [path.observations,entryObservation]
  exact congrArg (mergeLocalObservations (wrappedAddress linked) (prefixBlock linked)) (prefix_trace linked s)

theorem args_observation {linked : LinkedImage} {s : CPU}
    (path : LogicalLocalPath linked (wrappedAddress linked) s (digestArgsBlock linked) (digestArgs s)) :
    wrapperObservations s (digestArgsBlock linked) = argsObservation linked := by
  rw [path.observations,argsObservation,digest_arg_ops]
  rfl

theorem selector_observation {linked : LinkedImage} {s : CPU}
    (pc : s.pc = wrappedAddress linked + 58#64) :
    wrapperObservations s [selectorSite linked] = selectorObservation linked := by
  have op : scalarOp (selectorSite linked).instr = some selectorOp := by cases linked <;> rfl
  have wide : (selectorSite linked).encoding.width = 4 := by cases linked <;> rfl
  simp only [wrapperObservations,op,wide,pc,selectorObservation,selectorOp,Op.accesses,List.append_nil]

theorem jump_observation {linked : LinkedImage} {s : CPU} (pc : s.pc = resumePC linked .sha) :
    wrapperObservations s [siteAt linked 29] = resumeObservation linked .sha := by
  have op : scalarOp (siteAt linked 29).instr = some (.jump 6) := by cases linked <;> rfl
  have wide : (siteAt linked 29).encoding.width = 2 := by cases linked <;> rfl
  simp only [wrapperObservations,op,wide,pc,resumeObservation,Op.accesses,List.append_nil]

theorem restore_data {linked : LinkedImage} {s : CPU} :
    Discv5.Reseed.RISCV64.dataTrace (((endBlock linked).take 14).filterMap projectedInstruction) s =
      saveLocations.map (fun slot => Access.read (s.reg 2 + BitVec.ofNat 64 slot.2) .double) := by
  rw [restorePrefixOps,Discv5.Reseed.RISCV64.dataTrace_append,stack_restore_trace _ _ restores_stack_not_written]
  simp only [Discv5.Reseed.RISCV64.dataTrace,Op.accesses,List.append_nil]

theorem restore_observation {linked : LinkedImage} {s initial out : CPU}
    (path : LogicalLocalPath linked (wrappedAddress linked) s ((endBlock linked).take 14) out)
    (stack : s.reg 2 = wrapperFrame initial) :
    wrapperObservations s ((endBlock linked).take 14) = restoreObservation linked initial := by
  rw [path.observations,restoreObservation,restore_data,stack]

theorem return_observation {linked : LinkedImage} {s : CPU}
    (pc : s.pc = wrappedAddress linked + 100#64) :
    wrapperObservations s [siteAt linked 45] = retObservation linked := by
  have op := (restores_return_complete linked).2.2.1
  have wide : (siteAt linked 45).encoding.width = 2 := by cases linked <;> rfl
  simp only [wrapperObservations,op,wide,pc,retObservation,Op.accesses,List.append_nil]

end Discv5.Hash.RISCV64
