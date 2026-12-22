import ImportedProofs.Secp256k1Sign.StepIssuedARM64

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

variable {x y v z : State} {K L : Word → Prop} {j : Input} {pcs : List Word}

def commitTargets (l : LinkLayout) (base : Word) (i : Input) :=
  match i.check with
  | .ready es => destination l base .reseed ::
      (destinations l base (es.map (dispatch i.node i.events)) ++
        [destination l base .timers,destination l base .wakeup])
  | _ => []

theorem same_targets (l : LinkLayout) (base : Word) (pub : SameRequest i j) :
    commitTargets l base i = commitTargets l base j := by
  simp only [commitTargets,pub.check,pub.node,pub.events]

/-- Call entries following validation, including both mandatory final calls. -/
inductive CommitLog (L K : Word → Prop) (l : LinkLayout) (base : Word) (i : Input)
    (t : State) : State → List Word → Prop where
  | reject (h : i.check.status ≠ 0) : CommitLog L K l base i t t []
  | work {es v y z w targets}
      (ok : i.check = .ready es) (start : PreparedRun L K l base t v i es)
      (events : Dispatches l base (v.readReg64 .x19) (v.readReg64 (.gpr 22)) (v.readReg64 (.gpr 23)) v
        (es.map (dispatch i.node i.events)) y targets)
      (timer : TimerStage l base (v.readReg64 .x19) (v.readReg64 (.gpr 23)) i es y w)
      (wake : WakeStage l base (v.readReg64 .x19) (v.readReg64 (.gpr 23)) i w z)
      (leave : Succeeded l base z) :
      CommitLog L K l base i t (success z)
        ((seedEntry l base (runDecoded (clockTest ++ clockStores) t)).pc ::
          (targets ++ [(tailEntry l base false y).pc,(tailEntry l base true w).pc]))

theorem BodyRun.log (h : BodyRun L K l base i t x) :
    CommitLog L K l base i t x (commitTargets l base i) := by
  cases h with
  | reject failed =>
    have empty : commitTargets l base i = [] := by
      unfold commitTargets
      cases check : i.check <;> first | rfl | (rw [check] at failed; exact (failed rfl).elim)
    rw [empty]
    exact .reject failed
  | commit ok c =>
    obtain ⟨_,timer,wake⟩ := c.tail.order
    rw [commitTargets,ok]
    exact .work ok c.start c.events.path.issue timer wake c.result

theorem CommitLog.exact_targets (h : CommitLog L K l base i t x pcs) :
    pcs = commitTargets l base i := by
  cases h with
  | reject failed =>
    unfold commitTargets
    cases check : i.check <;> first | rfl | (rw [check] at failed; exact (failed rfl).elim)
  | work ok _ events _ _ _ =>
    rw [commitTargets,ok,events.targets]
    rfl

theorem CommitLog.bound (h : CommitLog L K l base i t x pcs) :
    pcs.length ≤ i.count / 16 + 3 := by
  cases h with
  | reject => exact Nat.zero_le _
  | work ok _ events _ _ _ =>
    have fit := ((ready_iff _ _).mp ok).2.1.extent.2.1
    have calls := events.bound
    simp only [List.length_map] at calls
    simp only [List.length_cons,List.length_append,List.length_nil]
    omega

end Discv5.Step.ARM64
