import ImportedProofs.Secp256k1Sign.StepTourLogX86_64
import ImportedProofs.Secp256k1Sign.StepTwinX86_64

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

variable {K L : Word → Prop} {v y z x : Cpu}

theorem PreparedRun.finish_pointer (h : PreparedRun L K l A base t v i es) :
    limit v = limit t := by
  obtain ⟨_,_,q⟩ := h
  exact q.stop

def iterations (base : Word) (t : Cpu) (i : Input) :=
  match i.check with
  | .ready es => tourSchedule base (t.regs.rsp) t.regs.r13 (limit t) i.node i.events i.count es
  | _ => []

inductive EventLog (L K : Word → Prop) (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word) (i : Input) (t : Cpu) :
    Cpu → List Iteration → Prop where
  | reject (failed : i.check.status ≠ 0) : EventLog L K l A base i t t []
  | work {es v y z xs} (ok : i.check = .ready es)
      (body : Committed L K l A base t v y z i es)
      (events : TourLog l A base v.regs.rbx v.regs.r13 v.regs.r14 v
        (es.map (dispatch i.node i.events)) y xs) :
      EventLog L K l A base i t (success z) xs

theorem BodyRun.events (h : BodyRun L K l A base i t x) :
    EventLog L K l A base i t x (iterations base t i) := by
  cases h with
  | reject failed =>
    have nil : iterations base t i = [] := by
      unfold iterations
      split
      next ok => rw [ok] at failed;exact (failed rfl).elim
      all_goals rfl
    rw [nil]
    exact .reject failed
  | commit ready c =>
    have trace := c.events.tour.record
    have finish := c.start.finish_pointer
    obtain ⟨_,_,q⟩ := c.start
    rw [q.stack,q.scratch,finish] at trace
    rw [iterations,ready]
    apply EventLog.work ready c
    rw [q.scratch]
    exact trace

theorem iteration_bound (base : Word) (t : Cpu) (i : Input) :
    (iterations base t i).length ≤ i.count/16 + 1 := by
  unfold iterations
  split
  next es ok =>
    have h := ((ready_iff _ _).mp ok).2.1.extent.2.1
    rw [tourSchedule_length]
    omega
  all_goals exact Nat.zero_le _

end Discv5.Step.X86_64
