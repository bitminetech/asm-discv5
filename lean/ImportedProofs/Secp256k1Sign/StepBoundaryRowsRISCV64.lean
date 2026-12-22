import ImportedProofs.Secp256k1Sign.StepRestoreRowsRISCV64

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


variable {K L Q M R : Word → Prop} {j : Input} {x v w t' x' v' : CPU} {tr tr' : Report}

theorem Completed.restore (h : Completed P L K l base s t x v i)
    (a : Permit P L K l base s i) :
    cursorData (leaveOps.map ordinary) x = restoreRows (s.reg 2 - 112) := by
  have survey := h.survey
  cases h.body with
  | reject failed =>
    rw [restore_data _,survey.stack]
  | @commit es v y z ready c =>
    have fixed := survey.globals.trans c.globals
    have before := c.returning survey a.retained (fixed 3 (.inl rfl)) (fixed 4 (.inr rfl))
    rw [restore_data _,before.stack]

def nameRows : Option NameTrace → ReadRows
  | none => []
  | some (_,ops) => [[]] ++ List.replicate ops.length ([])

theorem Round.key_rows {a} (h : Round l base b s p n t) (_first : inScan base b s p n)
    (key : NameLog l base n (execute (visitPath s b p n) s) t (some a)) :
    ∃ u, t = keyResume u ∧
      (∃ q layout m out, KeyRun l base (execute (visitPath s b p n) s) u n q layout m out a.1) ∧
      a.2 = keyPath (u.reg 10) ∧
      nameRows (some a) =
        [[]] ++ cursorData a.2 u := by
  cases key with
  | @call u _ _ _ _ _ _ child =>
    refine ⟨u,rfl,⟨_,_,_,_,child⟩,rfl,?_⟩
    simp only [nameRows,key_data]

structure BoundaryRows where
  opening : ReadRows
  checks : List ReadRows
  keys : List ReadRows
  advances : List ReadRows
  budget : ReadRows
  leave : ReadRows

def boundaryRows (s x : CPU) (i : Input) (tr : Report) : BoundaryRows :=
  ⟨openingData s i,tr.rows,tr.names.map nameRows,
    advanceRows tr.step.checks,budgetView s tr.budget,cursorData (leaveOps.map ordinary) x⟩

theorem Observed.boundary (one : Observed P L K l base s t x v i tr)
    (two : Observed Q M R l base w t' x' v' j tr')
    (a : Permit P L K l base s i) (d : Permit Q M R l base w j)
    (pub : Comparable P Q l base s w i j) :
    boundaryRows s x i tr = boundaryRows w x' j tr' := by
  have eq := one.same two a d pub
  subst tr'
  rw [boundaryRows,boundaryRows,pub.call.opening a d,
    one.record.run.restore a,two.record.run.restore d,pub.call.stack,pub.call.budgetView rfl]

end Discv5.Step.RISCV64
