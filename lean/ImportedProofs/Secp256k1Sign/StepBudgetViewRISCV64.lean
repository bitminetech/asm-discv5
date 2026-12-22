import ImportedProofs.Secp256k1Sign.StepOpeningRowsRISCV64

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


variable {K L : Word → Prop} {j : Input} {ops : List Operation} {xs : List Checkpoint}

def budgetView (s : CPU) (ops : List Operation) :=
  budgetRows (s.reg 14) ops.length

theorem BudgetLog.data (h : BudgetLog l base s t i xs ops)
    (a : Permit P L K l base s i) (survey : Survey P l base s t i) :
    if i.scratch < 65536 then budgetView s ops = []
    else ∃ v, Validation l base i.events (scanning s) 0 i.count v xs ∧
      Run l base v ops t ∧
      cursorData ops v = budgetView s ops := by
  unfold BudgetLog at h
  split at h
  next small =>
    rw [if_pos small,h]; rfl
  next room =>
    obtain ⟨first,_,v,walk,last,rfl,_⟩ := h
    have enough := Nat.le_of_not_lt room
    rw [if_neg room]
    refine ⟨v,walk,last,?_⟩
    rw [budget_data,budgetView]
    unfold capacityOps
    split
    next pc =>
      have f := survey.checked enough
      have final := last.result
      rw [capacityOps,if_pos pc] at final
      have kept := (budget_effect v base pc).2.2
      have eq : t.reg 21 = v.reg 21 := by
        rw [← final,kept.args 21 (by decide)]
      rw [← eq,f.actions,a.output_at_scan enough]
    · rfl

theorem PublicCall.budgetView {ops' : List Operation} (pub : PublicCall s t i j)
    (eq : ops = ops') :
    Discv5.Step.RISCV64.budgetView s ops = Discv5.Step.RISCV64.budgetView t ops' := by
  unfold Discv5.Step.RISCV64.budgetView
  rw [pub.output,eq]

end Discv5.Step.RISCV64
