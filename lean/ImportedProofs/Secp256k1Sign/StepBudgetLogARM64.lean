import ImportedProofs.Secp256k1Sign.StepReadScanARM64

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

variable {xs ys : List Checkpoint} {K L Q M R : Word → Prop} {v w y z : State} {j : Input}

theorem Validation.traverse (h : Validation l base b s p n t xs) :
    Traversal (halt l base b) (Discv5.Step.ARM64.more l base b) s p n t xs.length := by
  induction h with
  | last done => exact .finish done.1
  | more step _ ih =>
    cases step with
    | advance round tag pc read _ _ =>
      exact .next (.advance round tag pc read) ih

def BudgetLog (l : LinkLayout) (base : Word) (s t : State) (i : Input)
    (xs : List Checkpoint) (ops : List Instr) :=
  if i.scratch < 65536 then ops = [] else
    inScan base i.events (scanning s) 0 i.count ∧
    position (scanning s) = start (testedScratch s) ∧
    ∃ v, Validation l base i.events (scanning s) 0 i.count v xs ∧
      Run l base v (decodedEvents (capacityOps base v) v) t ∧ ops = capacityOps base v ∧
      ops = (if v.pc = base+460 then budgetPath (BitVec.ofNat 64 i.capacity) else [])

theorem Inspection.budget (h : Inspection l base s t i xs)
    (a : Permit P L K l base s i) :
    ∃ ops, BudgetLog l base s t i xs ops := by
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
      obtain ⟨_,_,_,live,code⟩ := a.entry.ready (by rwa [size]) g.stream
      have f := (g.grant.fetch first g.text walk.traverse .start live code).2
      have size := (congrArg BitVec.toNat (f.actions_eq g.keep)).trans g.size
      simp [← size]
    · rfl

theorem BudgetLog.same {ops ops'} (h : BudgetLog l base s t i xs ops)
    (k : BudgetLog l base w y j ys ops') (pub : PublicCall s w i j) :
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

end Discv5.Step.ARM64
