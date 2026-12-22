import ImportedProofs.Secp256k1Sign.StepServiceCostX86_64
import ImportedProofs.Secp256k1Sign.StepOutcomeX86_64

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

variable {buf : OnDatagram.Buffers} {c : Command} {a y z v : Cpu}
  {rootPtr workPtr actions : Word} {cmd : Option Command} {cmds : List (Option Command)}

def ServiceReceipt (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word) (buf : OnDatagram.Buffers) (s : Cpu)
    (cmd : Option Command) (t : Cpu) : Prop :=
  match cmd with
  | none => t = s
  | some c =>
    ∃ point out, ReachedPoint buf s point ∧ HandlerReceipt l A base point c out ∧
      BackRun l A base c out t ∧ t = loopHead base out

theorem EventReturn.receipt (h : EventReturn l A base buf s cmd t) :
    ServiceReceipt l A base buf s cmd t := by
  cases h with
  | skip => exact rfl
  | @call c out run back =>
    obtain ⟨fetch,jump,write,child⟩ := run
    exact ⟨⟨buf,s⟩,out,⟨rfl,rfl⟩,handler_receipt (a := ⟨buf,s⟩) child,back,rfl⟩

inductive Serviced (l : LinkLayout) (A : Crypto.Baseline.Authority) (base root work actions : Word) :
    Cpu → List (Option Command) → Cpu → Prop where
  | stop {s} (test : Polled l A base s (poll s)) :
      Serviced l A base root work actions s [] (poll s)
  | more {s t u cmd cmds}
      (one : Crossing l A base root work actions s cmd t)
      (receipt : ServiceReceipt l A base (buffers root work actions (poll s))
        (issueEvent (poll s)) cmd t)
      (rest : Serviced l A base root work actions t cmds u) :
      Serviced l A base root work actions s (cmd :: cmds) u

theorem Drained.receipts (h : Drained l A base rootPtr workPtr actions s cmds t) :
    Serviced l A base rootPtr workPtr actions s cmds t := by
  induction h with
  | stop test => exact .stop test
  | more one _ ih => exact .more one one.result.receipt ih

structure Services (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word) (s a y z v : Cpu) (i : Input) (es : List Event) : Prop where
  publication : Publication l A base s a y z v i es
  handlers : Serviced l A base s.regs.rdi s.regs.rcx s.regs.r8 a
    (es.map (dispatch i.node i.events)) y
  deadlines : ∃ w timer wake, TimerVisit.atCall l A base s.regs.rdi s.regs.r8 i es y w timer ∧
    timer.bounded ∧ WakeVisit.atCall l A base s.regs.rdi s.regs.r8 i w z wake

theorem Agreement.services (h : Agreement l A base s v i) (ok : i.check = .ready es) :
    ∃ a y z, Services l A base s a y z v i es := by
  obtain ⟨a,y,z,done⟩ := h.success es ok
  obtain ⟨w,timer,wake⟩ := done.deadlines
  obtain ⟨u,one⟩ := timer.visit
  obtain ⟨k,two⟩ := wake.visit
  exact ⟨a,y,z,done,done.calls.receipts,w,u,k,one,u.bound,two⟩

end Discv5.Step.X86_64
