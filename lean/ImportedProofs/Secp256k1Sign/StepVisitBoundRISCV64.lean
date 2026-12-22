import ImportedProofs.Secp256k1Sign.StepBudgetLogRISCV64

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

variable {a size kind : Word} {load : Word → Word}

theorem field_bound (t : Tag) : (fieldPath load a size t).length ≤ 13 := by
  cases t <;> simp only [fieldPath,packetPath,nodePath,endpointPath,portPath,entryPath] <;>
    (try split_ifs) <;> decide

theorem select_bound (kind : Word) (ts : List Tag) :
    (selector kind ts).length ≤ 2 * ts.length := by
  induction ts with
  | nil => exact Nat.le_refl 0
  | cons t ts ih =>
    simp only [selector,testedTags,List.flatMap_cons,List.length_append,List.length_cons,List.length_map]
    have k : (tagCode t).length = 2 := by cases t <;> rfl
    rw [k]
    split
    · simp
    · unfold selector at ih; omega

theorem body_bound : (bodyPath load a size kind).length ≤ 27 := by
  have k : (selector kind tags).length ≤ 12 := select_bound _ _
  unfold bodyPath
  rw [List.length_append]
  refine Nat.add_le_add k (show _ ≤ 15 from ?_)
  cases picked kind tags with
  | none => simp only [shellPath]; split_ifs <;> decide
  | some t =>
    have h : (minimumCode t).length = 2 := by cases t <;> rfl
    simp only [taggedPath]
    split
    · simp [h]
    · rw [List.length_append,List.length_map,h]
      exact Nat.add_le_add (Nat.le_refl 2) (field_bound t)

theorem visit_bound (s : CPU) (b : Stream) (p n : Nat) :
    (visitPath s b p n).length ≤ 42 := by
  have bound : (headerPath s).length ≤ 15 := by
    unfold headerPath itemPath
    split_ifs <;> decide
  unfold visitPath
  rw [List.length_append]
  refine Nat.add_le_add bound (show _ ≤ 27 from ?_)
  cases head b p n with
  | done | malformed => exact Nat.zero_le _
  | item => exact body_bound

theorem resume_bound (value : Word) : (keyPath value).length ≤ 5 := by
  unfold keyPath
  split <;> decide

theorem budget_bound (v : CPU) : (capacityOps base v).length ≤ 12 := by
  unfold capacityOps budgetPath
  split_ifs <;> decide

end Discv5.Step.RISCV64
