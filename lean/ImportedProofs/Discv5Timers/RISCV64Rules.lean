import ImportedProofs.Discv5Timers.RISCV64DecisionRules
import ImportedProofs.Discv5Timers.RISCV64PeerRule
import ImportedProofs.Discv5Timers.RISCV64ClockRule
import ImportedProofs.Discv5Timers.RISCV64MarkRule
import ImportedProofs.Discv5Timers.RISCV64Recover
import ImportedProofs.Discv5Timers.RISCV64RetireRule
import ImportedProofs.Discv5Timers.RISCV64PingRule
import ImportedProofs.Discv5Timers.RISCV64RefreshRule
import ImportedProofs.Discv5Timers.RISCV64AdvanceRule
import ImportedProofs.Discv5Timers.RISCV64Iteration
import ImportedProofs.Discv5Timers.RISCV64Enter

noncomputable section
namespace Discv5.Timers.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view Access advanceData)
open Discv5.NodeAdd.RISCV64 (Kept branchState)

open SendMessage (Layout)
open RequestDispatch
open LookupAdvance (Unchanged)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.LogDistance.RISCV64 (link)

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

open PacketEncode.RISCV64 (fixedRegs)
open RequestDispatch.RISCV64 (Known)
open Discv5.Bucket.RISCV64 (pushState savedGpr)

variable {p : Placement} {base : Word} {l : Layout} {i : Input} {b : Calls} {allocated : Bool} {code : Word → Prop} {initial s t u : Machine}
variable {op : Op} {j : Nat} {c : Driver p base l i b allocated code initial}

open Discv5.Bucket.RISCV64 (stack Frame)
open RequestDispatch.RISCV64 (Linear)

open Discv5.Bucket.RISCV64 (OrdinaryWordWrite)
open Discv5.ENREndpoint.RISCV64 (OrdinaryWrite)

structure Entry (c : Driver p base l i b allocated code initial) : Prop where
  origin : Start p base l i b allocated code initial
  guard : ∀ op s, Reached c op s → Guard p base initial s
  enter_g8 : ∀ t, Kept (pushState p initial base 13) t → t.mem = (pushState p initial base 13).mem →
      WordRead p t (l.scratch.base+8)
  enter_g24 : ∀ t, Kept (pushState p initial base 13) t → t.mem = (pushState p initial base 13).mem →
      WordRead p t (l.scratch.base+24)
  inspect_g0 : ∀ (j : Nat) s, Reached c (.check j) s →
    Inv p base l i allocated code initial (some (.check j)) s →
    ∀ t, Kept s t → t.mem = s.mem → ByteRead p t (request l j+124)
  inspect_g1 : ∀ (j : Nat) s, Reached c (.check j) s →
    Inv p base l i allocated code initial (some (.check j)) s →
    ∀ t, Kept s t → t.mem = s.mem → WordRead p t (request l j+128)
  inspect_g2 : ∀ (j : Nat) s, Reached c (.check j) s →
    Inv p base l i allocated code initial (some (.check j)) s →
    ∀ t, Kept s t → t.mem = s.mem → ByteRead p t (request l j+137)
  alarm_grant : ∀ s, Reached c .checkPing s →
    Inv p base l i allocated code initial (some .checkPing) s →
    ∀ t, Kept s t → t.mem = s.mem → WordRead p t (l.state+160)
  refreshGate_grant : ∀ s, Reached c .checkRefresh s →
    Inv p base l i allocated code initial (some .checkRefresh) s →
    ∀ t, Kept s t → t.mem = s.mem → WordRead p t (l.state+168)
  scan_g0 : ∀ (j : Nat) s, Reached c (.scan j) s →
    Inv p base l i allocated code initial (some (.scan j)) s →
    ∀ k < NodeFind.slotCount, ∀ t, Kept s t → t.mem = s.mem → ByteRead p t (node l k+104)
  scan_g1 : ∀ (j : Nat) s, Reached c (.scan j) s →
    Inv p base l i allocated code initial (some (.scan j)) s →
    ∀ k < NodeFind.slotCount, ∀ t, Kept s t → t.mem = s.mem → ByteRead p t (node l k+108)
  scan_g2 : ∀ (j : Nat) s, Reached c (.scan j) s →
    Inv p base l i allocated code initial (some (.scan j)) s →
    ∀ k < NodeFind.slotCount, ∀ t, Kept s t → t.mem = s.mem → WordRead p t (node l k+128)
  set_ping_grant : ∀ s, Reached c .armPing s →
    Inv p base l i allocated code initial (some .armPing) s →
    OrdinaryWordWrite (put (plusSecondState base i.now s) .nextPC (fallPC base 36))
      (l.state+160) (p.physical (l.state+160))
  set_ping_after : ∀ s, Reached c .armPing s →
    Inv p base l i allocated code initial (some .armPing) s →
    Guard p base initial (pingDeadlineState p base l.state i.now s)
  set_refresh_grant : ∀ s, Reached c .armRefresh s →
    Inv p base l i allocated code initial (some .armRefresh) s →
    OrdinaryWordWrite (put (nextRefreshState base i.now s) .nextPC (fallPC base 76))
      (l.state+168) (p.physical (l.state+168))
  set_pending_set : ∀ (j : Nat) s, Reached c (.pending j) s →
    Inv p base l i allocated code initial (some (.pending j)) s →
    OrdinaryWrite (put (busyState base s) .nextPC (fallPC base 65))
      (node l j+108) (p.physical (node l j+108)) 1
  set_pending_after : ∀ (j : Nat) s, Reached c (.pending j) s →
    Inv p base l i allocated code initial (some (.pending j)) s →
    Guard p base initial (markFlag p base (node l j) s)
  set_pending_grant : ∀ (j : Nat) s, Reached c (.pending j) s →
    Inv p base l i allocated code initial (some (.pending j)) s →
    OrdinaryWordWrite (put (addDelayState base i.now (markFlag p base (node l j) s))
      .nextPC (fallPC base 69)) (node l j+128) (p.physical (node l j+128))
  leave_grant : ∀ s, Reached c .leave s →
    Inv p base l i allocated code initial (some .leave) s →
    ExitPlatform p initial s base
  retire_host : ∀ (r : Fin 32) s, Reached c (.retire r.val) s →
    Inv p base l i allocated code initial (some (.retire r.val)) s →
    RequestEnd.RISCV64.TimerHost (c.retire r (request_endCall s base l.scratch.base (request l r.val)))
  ping_host : ∀ (j : Nat) s, Reached c (.ping j) s →
    Inv p base l i allocated code initial (some (.ping j)) s →
    RequestStart.RISCV64.LookupHost (c.ping j (request_startCall s base l.scratch.base (node l j)))
  start_host : ∀ s, Reached c .start s →
    Inv p base l i allocated code initial (some .start) s →
    LookupStart.RISCV64.TimerHost (c.start (lookup_startCall s base l.scratch.base (l.state)))
  advance_host : ∀ (k : Fin 4) s, Reached c (.advance k.val) s →
    Inv p base l i allocated code initial (some (.advance k.val)) s →
    LookupAdvance.RISCV64.SeedHost (c.advance k (lookup_advanceCall s base l.scratch.base (lookup l k.val)))

theorem Entry.rules (g : Entry c) :
    Rules l code b i allocated (ramView p) (Step c) (Audit c) initial
      (Inv p base l i allocated code initial) := by
  have o := g.origin
  obtain ⟨_,context⟩ := o.context
  have valid : ∀ j < NodeFind.slotCount, node l j ≠ 0 := fun _ lt => node_live context.space.valid lt
  intro fromOp op next edge s reached good ready
  cases edge with
  | enter =>
    change s = initial at good
    subst s
    exact enter_step o g.enter_g8 g.enter_g24
  | skip j _ due =>
    have step := inspect_step (c := c) (g.guard _ s reached) good.1 good.2 ready.here (g.inspect_g0 j s reached good) (g.inspect_g1 j s reached good) (g.inspect_g2 j s reached good)
    rw [if_neg due] at step
    exact step
  | expired j _ due =>
    have step := inspect_step (c := c) (g.guard _ s reached) good.1 good.2 ready.here (g.inspect_g0 j s reached good) (g.inspect_g1 j s reached good) (g.inspect_g2 j s reached good)
    rw [if_pos due] at step
    exact step
  | retire j lt due =>
    exact retire_step ⟨j,lt⟩ o good.1 good.2 due ready (g.guard _ s reached) (g.retire_host ⟨j,lt⟩ s reached good)
  | nextRequest j lt =>
    exact repeat_request (g.guard _ s reached) lt good.1 good.2
  | later due =>
    have step := alarm_step (c := c) (g.guard _ s reached) good.1 ready.here (g.alarm_grant s reached good)
    rw [if_neg due] at step
    exact step
  | due due =>
    have step := alarm_step (c := c) (g.guard _ s reached) good.1 ready.here (g.alarm_grant s reached good)
    rw [if_pos due] at step
    exact step
  | armPing =>
    exact set_ping (g.guard _ s reached) context.space o.linear (g.set_ping_grant s reached good) (g.set_ping_after s reached good) good.1
  | scan j lt =>
    exact scan_step (g.guard _ s reached) lt good.1 good.2 ready.here valid (g.scan_g0 j s reached good) (g.scan_g1 j s reached good) (g.scan_g2 j s reached good)
  | absent hit =>
    have step := winner_step (c := c) (g.guard _ s reached) good.1 good.2 valid
    rw [hit] at step
    exact step
  | found j hit =>
    have step := winner_step (c := c) (g.guard _ s reached) good.1 good.2 valid
    rw [hit] at step
    exact step
  | ping j hit =>
    exact ping_step j o good.1 good.2 hit ready (g.guard _ s reached) (g.ping_host j s reached good)
  | busy j full =>
    have step := allocation_step (c := c) (g.guard _ s reached) good.1 good.2
    rw [if_neg (by rw [full]; decide)] at step
    exact step
  | ok j full =>
    have step := allocation_step (c := c) (g.guard _ s reached) good.1 good.2
    rw [if_pos full] at step
    exact step
  | pending j _ =>
    exact set_pending (g.guard _ s reached) context.space o.linear (g.set_pending_set j s reached good) (g.set_pending_after j s reached good) (g.set_pending_grant j s reached good) good.1 good.2
  | waitRefresh due =>
    have step := refreshGate_step (c := c) (g.guard _ s reached) good.1 ready.here (g.refreshGate_grant s reached good)
    rw [if_neg due] at step
    exact step
  | refresh due =>
    have step := refreshGate_step (c := c) (g.guard _ s reached) good.1 ready.here (g.refreshGate_grant s reached good)
    rw [if_pos due] at step
    exact step
  | armRefresh =>
    exact set_refresh (g.guard _ s reached) context.space o.linear (g.set_refresh_grant s reached good) good.1
  | start =>
    exact start_step o good.1 good.2 ready (g.guard _ s reached) (g.start_host s reached good)
  | lookups =>
    exact begin_lookups (g.guard _ s reached) good.1
  | advance j lt =>
    exact advance_step ⟨j,lt⟩ o good.1 good.2 ready (g.guard _ s reached) (g.advance_host ⟨j,lt⟩ s reached good)
  | nextLookup j lt =>
    exact repeat_lookup (g.guard _ s reached) lt good.1 good.2
  | leave =>
    exact leave_step o good.1 (g.leave_grant s reached good)

theorem Entry.complete (g : Entry c) :
    (∃ es t, Execution c es t) ∧
    ∀ es t, Execution c es t →
      Chain (Audit c) (route i allocated) initial es t ∧
      (Returned initial t ∧ ∀ q, code q → (ramView p t).read8 q = (ramView p initial).read8 q) ∧
      Result l code b i allocated (ramView p initial) (ramView p t) :=
  g.rules.complete g.origin.schedule rfl

end Discv5.Timers.RISCV64
