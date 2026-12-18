import ImportedProofs.Discv5Timers.X86_64DecisionRules
import ImportedProofs.Discv5Timers.X86_64PeerRule
import ImportedProofs.Discv5Timers.X86_64ClockRule
import ImportedProofs.Discv5Timers.X86_64MarkRule
import ImportedProofs.Discv5Timers.X86_64Recover
import ImportedProofs.Discv5Timers.X86_64RetireRule
import ImportedProofs.Discv5Timers.X86_64PingRule
import ImportedProofs.Discv5Timers.X86_64RefreshRule
import ImportedProofs.Discv5Timers.X86_64AdvanceRule
import ImportedProofs.Discv5Timers.X86_64Iteration
import ImportedProofs.Discv5Timers.X86_64Enter

noncomputable section
namespace Discv5.Timers.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

open SendMessage (Layout)
open RequestDispatch
open LookupAdvance (Unchanged)
open Crypto.X86_64 (byteView byteView_read64)

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

open PacketEncode.X86_64 (fixedRegs)

variable {l : Layout} {i : Input} {b : Calls} {allocated : Bool} {code : Word → Prop} {initial s t u : Cpu}
variable {op : Op} {j : Nat} {c : Driver l i b allocated code initial}

variable {auth : MsgFinish.X86_64.Authority}



structure Entry (auth : MsgFinish.X86_64.Authority) (c : Driver l i b allocated code initial) : Prop where
  origin : Start l i b allocated code initial
  retire_host : ∀ (r : Fin 32) s, Reached c (.retire r.val) s →
    Inv l i allocated code initial (some (.retire r.val)) s →
    RequestEnd.X86_64.TimerHost auth (c.retire r (request_endCall initial.rip s))
  ping_host : ∀ (j : Nat) s, Reached c (.ping j) s →
    Inv l i allocated code initial (some (.ping j)) s →
    RequestStart.X86_64.LookupHost auth (c.ping j (request_startCall initial.rip s))
  start_host : ∀ s, Reached c .start s →
    Inv l i allocated code initial (some .start) s →
    LookupStart.X86_64.TimerHost auth (c.start (lookup_startCall initial.rip s))
  advance_host : ∀ (k : Fin 4) s, Reached c (.advance k.val) s →
    Inv l i allocated code initial (some (.advance k.val)) s →
    LookupAdvance.X86_64.SeedHost auth (c.advance k (lookup_advanceCall initial.rip s))

theorem Entry.rules (g : Entry auth c) :
    Rules l code b i allocated ((fun v : Cpu => byteView v.mem)) (Step c) (Audit auth c) initial
      (Inv l i allocated code initial) := by
  have o := g.origin
  obtain ⟨_,context⟩ := o.context
  have valid : ∀ j < NodeFind.slotCount, node l j ≠ 0 := fun _ lt => node_live context.space.valid lt
  intro fromOp op next edge s reached good ready
  cases edge with
  | enter =>
    change s = initial at good
    subst s
    exact enter_step o
  | skip j _ due =>
    have step := inspect_step (c := c) (auth := auth) o.entry o.valid good.1 good.2 ready.here
    rw [if_neg due] at step
    exact step
  | expired j _ due =>
    have step := inspect_step (c := c) (auth := auth) o.entry o.valid good.1 good.2 ready.here
    rw [if_pos due] at step
    exact step
  | retire j lt due =>
    exact retire_step ⟨j,lt⟩ o good.1 good.2 due ready (g.retire_host ⟨j,lt⟩ s reached good)
  | nextRequest j lt =>
    exact repeat_request o.entry o.valid lt good.1 good.2
  | later due =>
    have step := alarm_step (c := c) (auth := auth) o.entry o.valid good.1 ready.here
    rw [if_neg due] at step
    exact step
  | due due =>
    have step := alarm_step (c := c) (auth := auth) o.entry o.valid good.1 ready.here
    rw [if_pos due] at step
    exact step
  | armPing =>
    exact set_ping o.entry context.space o.image good.1
  | scan j lt =>
    exact scan_step o.entry o.valid lt good.1 good.2 ready.here valid
  | absent hit =>
    have step := winner_step (c := c) (auth := auth) o.entry o.valid good.1 good.2 valid
    rw [hit] at step
    exact step
  | found j hit =>
    have step := winner_step (c := c) (auth := auth) o.entry o.valid good.1 good.2 valid
    rw [hit] at step
    exact step
  | ping j hit =>
    exact ping_step j o good.1 good.2 hit ready (g.ping_host j s reached good)
  | busy j full =>
    have step := allocation_step (c := c) (auth := auth) o.entry o.valid good.1 good.2
    rw [if_neg (by rw [full]; decide)] at step
    exact step
  | ok j full =>
    have step := allocation_step (c := c) (auth := auth) o.entry o.valid good.1 good.2
    rw [if_pos full] at step
    exact step
  | pending j _ =>
    exact set_pending o.entry context.space o.image good.1 good.2
  | waitRefresh due =>
    have step := refreshGate_step (c := c) (auth := auth) o.entry o.valid good.1 ready.here
    rw [if_neg due] at step
    exact step
  | refresh due =>
    have step := refreshGate_step (c := c) (auth := auth) o.entry o.valid good.1 ready.here
    rw [if_pos due] at step
    exact step
  | armRefresh =>
    exact set_refresh o.entry context.space o.image good.1
  | start =>
    exact start_step o good.1 good.2 ready (g.start_host s reached good)
  | lookups =>
    exact begin_lookups o.entry good.1
  | advance j lt =>
    exact advance_step ⟨j,lt⟩ o good.1 good.2 ready (g.advance_host ⟨j,lt⟩ s reached good)
  | nextLookup j lt =>
    exact repeat_lookup o.entry o.valid lt good.1 good.2
  | leave =>
    exact leave_step o good.1

theorem Entry.complete (g : Entry auth c) :
    (∃ es t, Execution c es t) ∧
    ∀ es t, Execution c es t →
      Chain (Audit auth c) (route i allocated) initial es t ∧
      (Returned initial t ∧ ∀ q, code q → (byteView t.mem).read8 q = (byteView initial.mem).read8 q) ∧
      Result l code b i allocated (byteView initial.mem) (byteView t.mem) :=
  g.rules.complete g.origin.schedule rfl

end Discv5.Timers.X86_64
