import ImportedProofs.Secp256k1Sign.StepRestoreRowsARM64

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


variable {K L Q M R : Word → Prop} {j : Input} {x v w t' x' v' : State} {tr tr' : Report}

theorem Completed.restore (h : Completed P L K l base s t x v i)
    (a : Permit P L K l base s i) :
    cursorData leaveOps x = restoreRows (s.sp - 96) := by
  have survey := h.survey
  cases h.body with
  | reject failed =>
    rw [restore_data (a.reject _ survey failed),survey.stack]
  | @commit es v y z ready c =>
    have before := c.returning survey a.retained
    rw [restore_data (a.release _ _ _ _ _ survey ready c),before.stack]

def nameRows : Option NameTrace → ReadRows
  | none => []
  | some (_,ops) => [[]] ++ List.replicate ops.length ([])

theorem Round.key_rows {a} (h : Round l base b s p n t) (_first : inScan base b s p n)
    (key : NameLog l base n (runDecoded (visitPath s b p n) s) t (some a)) :
    ∃ u, t = keyResume u ∧
      (KeyRun l base (runDecoded (visitPath s b p n) s) u n a.1) ∧
      a.2 = keyPath (u.readReg64 .x0) ∧
      nameRows (some a) =
        cursorData [branch l .ownedKey] (runDecoded (visitPath s b p n) s) ++ cursorData a.2 u := by
  cases key with
  | @call u _ _ child =>
    refine ⟨u,rfl,child,rfl,?_⟩
    simp only [nameRows,call_data,key_data]

structure BoundaryRows where
  opening : ReadRows
  checks : List ReadRows
  keys : List ReadRows
  advances : List ReadRows
  budget : ReadRows
  leave : ReadRows

def boundaryRows (s x : State) (i : Input) (tr : Report) : BoundaryRows :=
  ⟨openingData s i,tr.rows,tr.names.map nameRows,
    advanceRows tr.step.checks,budgetView s tr.budget,cursorData leaveOps x⟩

theorem Observed.boundary (one : Observed P L K l base s t x v i tr)
    (two : Observed Q M R l base w t' x' v' j tr')
    (a : Permit P L K l base s i) (d : Permit Q M R l base w j)
    (pub : Comparable P Q l base s w i j) :
    boundaryRows s x i tr = boundaryRows w x' j tr' := by
  have eq := one.same two a d pub
  subst tr'
  rw [boundaryRows,boundaryRows,pub.call.opening a d,
    one.record.run.restore a,two.record.run.restore d,pub.call.stack,pub.call.budgetView rfl]

end Discv5.Step.ARM64
