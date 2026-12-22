import ImportedProofs.Secp256k1Sign.StepServiceCostRISCV64
import ImportedProofs.Secp256k1Sign.StepOutcomeRISCV64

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

variable {buf : OnDatagram.Buffers} {c : Command} {a y z v : CPU}
  {rootPtr workPtr actions : Word} {cmd : Option Command} {cmds : List (Option Command)}

def ServiceReceipt (l : LinkLayout) (base : Word) (buf : OnDatagram.Buffers) (s : CPU)
    (cmd : Option Command) (t : CPU) : Prop :=
  match cmd with
  | none => t = s
  | some c =>
    ∃ point out, ReachedPoint l base buf s c point ∧ HandlerReceipt l base point c out ∧
      BackRun l base c out t ∧ t = loopHead base out

theorem EventReturn.receipt (h : EventReturn l base buf s cmd t) :
    ServiceReceipt l base buf s cmd t := by
  cases h with
  | skip => exact rfl
  | @call c out run back =>
    obtain ⟨site,m,jump,child⟩ := run
    exact ⟨⟨buf,s,m⟩,out,⟨rfl,rfl,site,jump⟩,handler_receipt (a := ⟨buf,s,m⟩) child,back,rfl⟩

inductive Serviced (l : LinkLayout) (base root work actions : Word) :
    CPU → List (Option Command) → CPU → Prop where
  | stop {s} (test : Polled l base s (poll s)) :
      Serviced l base root work actions s [] (poll s)
  | more {s t u cmd cmds}
      (one : Crossing l base root work actions s cmd t)
      (receipt : ServiceReceipt l base (buffers root work actions (poll s))
        (issueEvent (poll s)) cmd t)
      (rest : Serviced l base root work actions t cmds u) :
      Serviced l base root work actions s (cmd :: cmds) u

theorem Drained.receipts (h : Drained l base rootPtr workPtr actions s cmds t) :
    Serviced l base rootPtr workPtr actions s cmds t := by
  induction h with
  | stop test => exact .stop test
  | more one _ ih => exact .more one one.result.receipt ih

structure Services (l : LinkLayout) (base : Word) (s a y z v : CPU) (i : Input) (es : List Event) : Prop where
  publication : Publication l base s a y z v i es
  handlers : Serviced l base (s.reg 10) (s.reg 13) (s.reg 14) a
    (es.map (dispatch i.node i.events)) y
  deadlines : ∃ w timer wake, TimerVisit.atCall l base (s.reg 10) (s.reg 14) i es y w timer ∧
    timer.bounded ∧ WakeVisit.atCall l base (s.reg 10) (s.reg 14) i w z wake

theorem Agreement.services (h : Agreement l base s v i) (ok : i.check = .ready es) :
    ∃ a y z, Services l base s a y z v i es := by
  obtain ⟨a,y,z,done⟩ := h.success es ok
  obtain ⟨w,timer,wake⟩ := done.deadlines
  obtain ⟨u,one⟩ := timer.visit
  obtain ⟨k,two⟩ := wake.visit
  exact ⟨a,y,z,done,done.calls.receipts,w,u,k,one,u.bound,two⟩

end Discv5.Step.RISCV64
