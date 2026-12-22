import ImportedProofs.Secp256k1Sign.StepReadScanRISCV64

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

variable {xs ys : List Checkpoint} {K L Q M R : Word → Prop} {v w y z : CPU} {j : Input}

def BudgetLog (l : LinkLayout) (base : Word) (s t : CPU) (i : Input)
    (xs : List Checkpoint) (ops : List Operation) :=
  if i.scratch < 65536 then ops = [] else
    inScan base i.events (scanning s) 0 i.count ∧
    (scanning s).reg 22 = start (testedScratch s) ∧
    ∃ v, Validation l base i.events (scanning s) 0 i.count v xs ∧
      Run l base v (capacityOps base v) t ∧ ops = capacityOps base v ∧
      ops = (if v.pc = base+358 then budgetPath (BitVec.ofNat 64 i.capacity) else [])

theorem Inspection.budget (h : Inspection l base s t i xs)
    (a : Permit P L K l base s i) (survey : Survey P l base s t i) :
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
      have f := survey.checked enough
      have size := (congrArg BitVec.toNat (f.actions_eq g.keep)).trans g.size
      have final := last.result
      rw [capacityOps,if_pos pc] at final
      have kept := (budget_effect v base pc).2.2
      have eq : actionSize t = actionSize v := by
        rw [actionSize,actionSize,← final,kept.memory,kept.args 21 (by decide)]
      rw [eq] at size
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

end Discv5.Step.RISCV64
