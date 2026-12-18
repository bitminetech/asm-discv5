import ImportedProofs.Discv5Timers.ARM64DecisionRules
import ImportedProofs.Discv5Timers.ARM64PeerRule
import ImportedProofs.Discv5Timers.ARM64ClockRule
import ImportedProofs.Discv5Timers.ARM64MarkRule
import ImportedProofs.Discv5Timers.ARM64Recover
import ImportedProofs.Discv5Timers.ARM64RetireRule
import ImportedProofs.Discv5Timers.ARM64PingRule
import ImportedProofs.Discv5Timers.ARM64RefreshRule
import ImportedProofs.Discv5Timers.ARM64AdvanceRule
import ImportedProofs.Discv5Timers.ARM64Iteration
import ImportedProofs.Discv5Timers.ARM64Enter

noncomputable section
namespace Discv5.Timers.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation)

open SendMessage (Layout)
open RequestDispatch
open LookupAdvance (Unchanged)


set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

open PacketEncode.ARM64 (fixedRegs)
open Discv5.Bucket.ARM64 (pushed)

variable {l : Layout} {i : Input} {b : Calls} {allocated : Bool} {code : Word → Prop} {initial s t u : State}
variable {op : Op} {j : Nat} {c : Driver l i b allocated code initial}

open Discv5.Bucket.ARM64 (stack savedBytes saved_length setupTrace)

structure Entry (c : Driver l i b allocated code initial) : Prop where
  origin : Start l i b allocated code initial
  enter_g8 : (pushed initial 6).mem.canRead (l.scratch.base+8) 8 = true
  enter_g24 : (pushed initial 6).mem.canRead (l.scratch.base+24) 8 = true
  inspect_g0 : ∀ (j : Nat) s, Reached c (.check j) s →
    Inv l i allocated code initial (some (.check j)) s →
    s.mem.canRead (request l j+124) 1 = true
  inspect_g1 : ∀ (j : Nat) s, Reached c (.check j) s →
    Inv l i allocated code initial (some (.check j)) s →
    s.mem.canRead (request l j+128) 8 = true
  inspect_g2 : ∀ (j : Nat) s, Reached c (.check j) s →
    Inv l i allocated code initial (some (.check j)) s →
    s.mem.canRead (request l j+137) 1 = true
  alarm_grant : ∀ s, Reached c .checkPing s →
    Inv l i allocated code initial (some .checkPing) s →
    s.mem.canRead (l.state+160) 8 = true
  refreshGate_grant : ∀ s, Reached c .checkRefresh s →
    Inv l i allocated code initial (some .checkRefresh) s →
    s.mem.canRead (l.state+168) 8 = true
  scan_g0 : ∀ (j : Nat) s, Reached c (.scan j) s →
    Inv l i allocated code initial (some (.scan j)) s →
    ∀ k < NodeFind.slotCount, s.mem.canRead (node l k+104) 1 = true
  scan_g1 : ∀ (j : Nat) s, Reached c (.scan j) s →
    Inv l i allocated code initial (some (.scan j)) s →
    ∀ k < NodeFind.slotCount, s.mem.canRead (node l k+108) 1 = true
  scan_g2 : ∀ (j : Nat) s, Reached c (.scan j) s →
    Inv l i allocated code initial (some (.scan j)) s →
    ∀ k < NodeFind.slotCount, s.mem.canRead (node l k+128) 8 = true
  set_ping_grant : ∀ s, Reached c .armPing s →
    Inv l i allocated code initial (some .armPing) s →
    s.mem.canWrite (l.state+160) 8 = true
  set_refresh_grant : ∀ s, Reached c .armRefresh s →
    Inv l i allocated code initial (some .armRefresh) s →
    s.mem.canWrite (l.state+168) 8 = true
  set_pending_set : ∀ (j : Nat) s, Reached c (.pending j) s →
    Inv l i allocated code initial (some (.pending j)) s →
    s.mem.canWrite (node l j+108) 1 = true
  set_pending_grant : ∀ (j : Nat) s, Reached c (.pending j) s →
    Inv l i allocated code initial (some (.pending j)) s →
    s.mem.canWrite (node l j+128) 8 = true
  leave_grant : ∀ s, Reached c .leave s →
    Inv l i allocated code initial (some .leave) s →
    ∀ q, (stack initial).Contains q → s.mem.canRead q 1 = true
  retire_host : ∀ (r : Fin 32) s, Reached c (.retire r.val) s →
    Inv l i allocated code initial (some (.retire r.val)) s →
    RequestEnd.ARM64.TimerHost (c.retire r (request_endCall initial.pc s))
  retire_exec : ∀ (r : Fin 32) s, Reached c (.retire r.val) s →
    Inv l i allocated code initial (some (.retire r.val)) s →
    ∀ ys t, RequestEnd.ARM64.Execution (c.retire r (request_endCall initial.pc s)) ys t →
      ∀ z : Site, t.mem.canExec (sitePC initial.pc z) 4 = true
  ping_host : ∀ (j : Nat) s, Reached c (.ping j) s →
    Inv l i allocated code initial (some (.ping j)) s →
    RequestStart.ARM64.LookupHost (c.ping j (request_startCall initial.pc s))
  ping_exec : ∀ (j : Nat) s, Reached c (.ping j) s →
    Inv l i allocated code initial (some (.ping j)) s →
    ∀ ys t, RequestStart.ARM64.Execution (c.ping j (request_startCall initial.pc s)) ys t →
      ∀ z : Site, t.mem.canExec (sitePC initial.pc z) 4 = true
  start_host : ∀ s, Reached c .start s →
    Inv l i allocated code initial (some .start) s →
    LookupStart.ARM64.TimerHost (c.start (lookup_startCall initial.pc s))
  start_exec : ∀ s, Reached c .start s →
    Inv l i allocated code initial (some .start) s →
    ∀ ys t, LookupStart.ARM64.Execution (c.start (lookup_startCall initial.pc s)) ys t →
      ∀ z : Site, t.mem.canExec (sitePC initial.pc z) 4 = true
  advance_host : ∀ (k : Fin 4) s, Reached c (.advance k.val) s →
    Inv l i allocated code initial (some (.advance k.val)) s →
    LookupAdvance.ARM64.SeedHost (c.advance k (lookup_advanceCall initial.pc s))
  advance_exec : ∀ (k : Fin 4) s, Reached c (.advance k.val) s →
    Inv l i allocated code initial (some (.advance k.val)) s →
    ∀ ys t, LookupAdvance.ARM64.Execution (c.advance k (lookup_advanceCall initial.pc s)) ys t →
      ∀ z : Site, t.mem.canExec (sitePC initial.pc z) 4 = true

theorem Entry.rules (g : Entry c) :
    Rules l code b i allocated ((fun v : State => v.mem)) (Step c) (Audit c) initial
      (Inv l i allocated code initial) := by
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
    have step := inspect_step (c := c) o.entry good.1 good.2 ready.here (g.inspect_g0 j s reached good) (g.inspect_g1 j s reached good) (g.inspect_g2 j s reached good)
    rw [if_neg due] at step
    exact step
  | expired j _ due =>
    have step := inspect_step (c := c) o.entry good.1 good.2 ready.here (g.inspect_g0 j s reached good) (g.inspect_g1 j s reached good) (g.inspect_g2 j s reached good)
    rw [if_pos due] at step
    exact step
  | retire j lt due =>
    exact retire_step ⟨j,lt⟩ o good.1 good.2 due ready (g.retire_host ⟨j,lt⟩ s reached good) (g.retire_exec ⟨j,lt⟩ s reached good)
  | nextRequest j lt =>
    exact repeat_request o.entry lt good.1 good.2
  | later due =>
    have step := alarm_step (c := c) o.entry good.1 ready.here (g.alarm_grant s reached good)
    rw [if_neg due] at step
    exact step
  | due due =>
    have step := alarm_step (c := c) o.entry good.1 ready.here (g.alarm_grant s reached good)
    rw [if_pos due] at step
    exact step
  | armPing =>
    exact set_ping o.entry context.space o.image (g.set_ping_grant s reached good) good.1
  | scan j lt =>
    exact scan_step o.entry lt good.1 good.2 ready.here valid (g.scan_g0 j s reached good) (g.scan_g1 j s reached good) (g.scan_g2 j s reached good)
  | absent hit =>
    have step := winner_step (c := c) o.entry good.1 good.2 valid
    rw [hit] at step
    exact step
  | found j hit =>
    have step := winner_step (c := c) o.entry good.1 good.2 valid
    rw [hit] at step
    exact step
  | ping j hit =>
    exact ping_step j o good.1 good.2 hit ready (g.ping_host j s reached good) (g.ping_exec j s reached good)
  | busy j full =>
    have step := allocation_step (c := c) o.entry good.1 good.2
    rw [if_neg (by rw [full]; decide)] at step
    exact step
  | ok j full =>
    have step := allocation_step (c := c) o.entry good.1 good.2
    rw [if_pos full] at step
    exact step
  | pending j _ =>
    exact set_pending o.entry context.space o.image (g.set_pending_set j s reached good) (g.set_pending_grant j s reached good) good.1 good.2
  | waitRefresh due =>
    have step := refreshGate_step (c := c) o.entry good.1 ready.here (g.refreshGate_grant s reached good)
    rw [if_neg due] at step
    exact step
  | refresh due =>
    have step := refreshGate_step (c := c) o.entry good.1 ready.here (g.refreshGate_grant s reached good)
    rw [if_pos due] at step
    exact step
  | armRefresh =>
    exact set_refresh o.entry context.space o.image (g.set_refresh_grant s reached good) good.1
  | start =>
    exact start_step o good.1 good.2 ready (g.start_host s reached good) (g.start_exec s reached good)
  | lookups =>
    exact begin_lookups o.entry good.1
  | advance j lt =>
    exact advance_step ⟨j,lt⟩ o good.1 good.2 ready (g.advance_host ⟨j,lt⟩ s reached good) (g.advance_exec ⟨j,lt⟩ s reached good)
  | nextLookup j lt =>
    exact repeat_lookup o.entry lt good.1 good.2
  | leave =>
    exact leave_step o good.1 (g.leave_grant s reached good)

theorem Entry.complete (g : Entry c) :
    (∃ es t, Execution c es t) ∧
    ∀ es t, Execution c es t →
      Chain (Audit c) (route i allocated) initial es t ∧
      (Returned initial t ∧ ∀ q, code q → t.mem.read8 q = initial.mem.read8 q) ∧
      Result l code b i allocated initial.mem t.mem :=
  g.rules.complete g.origin.schedule rfl

end Discv5.Timers.ARM64
