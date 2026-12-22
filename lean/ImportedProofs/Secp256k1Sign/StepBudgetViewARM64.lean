import ImportedProofs.Secp256k1Sign.StepOpeningRowsARM64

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


variable {K L : Word → Prop} {j : Input} {ops : List Instr} {xs : List Checkpoint}

def budgetView (s : State) (ops : List Instr) :=
  budgetRows (s.readReg64 .x4) ops.length

theorem BudgetLog.data (h : BudgetLog l base s t i xs ops)
    (a : Permit P L K l base s i) :
    if i.scratch < 65536 then budgetView s ops = []
    else ∃ v, Validation l base i.events (scanning s) 0 i.count v xs ∧
      Run l base v (decodedEvents ops v) t ∧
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
    have g := a.survey.scan enough
    have size := a.survey.size
    unfold scratchBytes at size
    obtain ⟨_,_,_,live,code⟩ := a.entry.ready (by rwa [size]) g.stream
    have f := (g.grant.fetch first g.text walk.traverse .start live code).2
    rw [budget_data,budgetView,f.actions,a.output_at_scan enough]

theorem PublicCall.budgetView {ops' : List Instr} (pub : PublicCall s t i j)
    (eq : ops = ops') :
    Discv5.Step.ARM64.budgetView s ops = Discv5.Step.ARM64.budgetView t ops' := by
  unfold Discv5.Step.ARM64.budgetView
  rw [pub.output,eq]

end Discv5.Step.ARM64
