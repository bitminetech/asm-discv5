import ImportedProofs.Secp256k1Sign.StepReadScanX86_64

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

variable {xs ys : List Checkpoint} {K L Q M R : Word → Prop} {v w y z : Cpu} {j : Input} {exec : Word → Prop}

theorem Validation.traverse (h : Validation l exec base b s p n t xs) :
    Traversal (halt l base b) (Discv5.Step.X86_64.more l base b) s p n t xs.length := by
  induction h with
  | last done => exact .finish done.1
  | more step _ ih =>
    cases step with
    | advance round tag pc live back apart _ _ =>
      exact .next (.advance round tag pc live back apart) ih

def BudgetLog (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word) (s t : Cpu) (i : Input)
    (xs : List Checkpoint) (ops : List Instr) :=
  if i.scratch < 65536 then ops = [] else
    inScan base i.events (scanning s) 0 i.count ∧
    position (scanning s) = start (testedScratch s) ∧
    ∃ v, Validation l A.executable base i.events (scanning s) 0 i.count v xs ∧
      Run l A.executable base v (capacityOps base v) t ∧ ops = capacityOps base v ∧
      ops = (if v.rip = base+491 then budgetPath (BitVec.ofNat 64 i.capacity) else [])

theorem Inspection.budget (h : Inspection l A base s t i xs)
    (a : Permit P L K l A base s i) :
    ∃ ops, BudgetLog l A base s t i xs ops := by
  unfold Inspection at h
  unfold BudgetLog
  split at h
  next small => exact ⟨[],by rw [if_pos small]⟩
  next room =>
    obtain ⟨first,addr,v,walk,last,_⟩ := h
    have enough := Nat.le_of_not_lt room
    have g := a.survey.scan enough
    refine ⟨capacityOps base v,?_⟩
    rw [if_neg room]
    refine ⟨first,addr,v,walk,last,rfl,?_⟩
    unfold capacityOps
    split
    next pc =>
      have size := a.survey.size
      unfold scratchBytes at size
      obtain ⟨_,_,_,code⟩ := a.entry.ready (by rwa [size]) g.data g.stream
      have f := (g.grant.fetch first g.text walk.traverse .start code).2
      have size := (congrArg BitVec.toNat (f.actions_eq g.keep)).trans g.size
      simp [← size]
    · rfl

theorem BudgetLog.same {ops ops'} (h : BudgetLog l A base s t i xs ops)
    (k : BudgetLog l A base w y j ys ops') (pub : PublicCall s w i j) :
    ops = ops' := by
  have c := pub.request
  unfold BudgetLog at h k
  rw [← c.scratch,← c.events,← c.count,← c.capacity] at k
  split at h
  next small =>
    rw [if_pos small] at k
    exact h.trans k.symm
  next room =>
    rw [if_neg room] at k
    obtain ⟨first,addr,_,walk,_,_,a⟩ := h
    obtain ⟨first',addr',_,other,_,_,d⟩ := k
    have eq := (walk.same other first first' (by
      apply BitVec.eq_of_toNat_eq
      rw [← first.2.position,← first'.2.position,addr,addr',pub.offset (Nat.le_of_not_lt room)])).2
    rw [a,d,eq]

end Discv5.Step.X86_64
