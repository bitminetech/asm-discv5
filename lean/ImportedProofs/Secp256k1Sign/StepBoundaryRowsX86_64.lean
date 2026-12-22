import ImportedProofs.Secp256k1Sign.StepRestoreRowsX86_64

namespace Discv5.Step.X86_64

open X86
open Zero.ARM64 (Within)
open Crypto.X86_64 (byteView byteView_read byteView_read64)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : Cpu}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word} {A : Crypto.Baseline.Authority}

open Crypto.ARM64.Imported (DataAccess)
open Crypto.Poly1305.X86_64 (localAccesses)

variable {K L Q M R : Word → Prop} {j : Input} {x v w t' x' v' : Cpu} {tr tr' : Report}

theorem Completed.restore (h : Completed P L K l A base s t x v i)
    (a : Permit P L K l A base s i) :
    cursorData leaveOps x = restoreRows (s.regs.rsp - 72) := by
  have survey := h.survey
  cases h.body with
  | reject failed =>
    rw [restore_data survey.live,survey.stack]
  | @commit es v y z ready c =>
    have before := c.returning survey a.retained
    rw [restore_data before.live,before.stack]

def nameRows (stack : Word) : Option NameTrace → ReadRows
  | none => []
  | some (_,ops) => [some [⟨true,stack-8,8⟩]] ++ List.replicate ops.length (some [])

theorem Round.key_rows {a} (h : Round l base b s p n t) (first : inScan base b s p n)
    (key : NameLog l base n (execute (visitPath s b p n) s) t (some a)) :
    ∃ u, t = keyResume u ∧
      (∃ auth, KeyRun l base (execute (visitPath s b p n) s) u n auth a.1) ∧
      a.2 = keyPath (u.regs.rax) ∧
      nameRows s.regs.rsp (some a) =
        cursorData [branch l .ownedKey] (execute (visitPath s b p n) s) ++ cursorData a.2 u := by
  cases key with
  | @call u _ _ _ child =>
    refine ⟨u,rfl,⟨_,child⟩,rfl,?_⟩
    simp only [nameRows,call_data,key_data,h.stack_before first]

structure BoundaryRows where
  opening : ReadRows
  checks : List ReadRows
  keys : List ReadRows
  advances : List ReadRows
  budget : ReadRows
  leave : ReadRows

def boundaryRows (s x : Cpu) (i : Input) (tr : Report) : BoundaryRows :=
  ⟨openingData s i,tr.rows,tr.names.map (nameRows (s.regs.rsp-72)),
    advanceRows (s.regs.rsp-72) tr.step.checks,budgetView s tr.budget,cursorData leaveOps x⟩

theorem Observed.boundary (one : Observed P L K l A base s t x v i tr)
    (two : Observed Q M R l A base w t' x' v' j tr')
    (a : Permit P L K l A base s i) (d : Permit Q M R l A base w j)
    (pub : Comparable P Q l A base s w i j) :
    boundaryRows s x i tr = boundaryRows w x' j tr' := by
  have eq := one.same two a d pub
  subst tr'
  rw [boundaryRows,boundaryRows,pub.call.opening a d,
    one.record.run.restore a,two.record.run.restore d,pub.call.stack,pub.call.budgetView rfl]

end Discv5.Step.X86_64
