import ImportedProofs.Discv5Timers.Ownership
import ImportedProofs.Discv5Timers.RISCV64Reads
import ImportedProofs.Discv5Timers.RISCV64Access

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

open SendMessage (Every)

open SendMessage (Covers)

structure Boundary (c : Driver p base l i b allocated code initial) : Prop where
  env : Entry c
  fetch : ∀ q, (callerCode base).Contains q → p.executable q
  data : ∀ q, localByte l q → p.readable q ∧ p.writable q

def locals (es : List Event) := es.flatMap Event.wrapper

theorem permitted (o : Start p base l i b allocated code initial) (within : InBounds op) :
    Every (Authorized l (callerCode base).Contains) (localTrace initial base l.scratch.base l.state i op) := by
  cases op with
  | enter => exact checked_enter o
  | check j => exact checked_check o within
  | retire j => exact checked_retire o
  | nextRequest j => exact checked_nextRequest o
  | checkPing => exact checked_checkPing o
  | armPing => exact checked_armPing o
  | scan j => exact checked_scan o within
  | testPeer => exact checked_testPeer o
  | ping j => exact checked_ping o
  | allocation j => exact checked_allocation o
  | pending j => exact checked_pending o within
  | checkRefresh => exact checked_checkRefresh o
  | armRefresh => exact checked_armRefresh o
  | start => exact checked_start o
  | lookups => exact checked_lookups o
  | advance j => exact checked_advance o
  | nextLookup j => exact checked_nextLookup o
  | leave => exact checked_leave o

theorem checked_ops (o : Start p base l i b allocated code initial) {e} (within : InBounds op) (run : Audit c op s e t) :
    Every (Authorized l (callerCode base).Contains) e.wrapper := by
  cases run <;> exact permitted o within

theorem local_safe (g : Entry c) {es} (run : Execution c es t) :
    Every (Authorized l (callerCode base).Contains) (locals es) := by
  have chain := (g.complete.2 _ _ run).1
  suffices aux : ∀ xs s es t, Chain (Audit c) xs s es t →
      (∀ op ∈ xs, InBounds op) → Every (Authorized l (callerCode base).Contains) (locals es) from
    aux _ _ _ _ chain (fun _ => in_bounds)
  intro xs s es t path
  induction path with
  | nil => exact fun _ => .nil
  | cons one _ ih =>
    intro within
    exact (checked_ops g.origin (within _ (.head _)) one).append (ih (fun op h => within op (.tail _ h)))

theorem owned {q : Word} (hit : localByte l q) : privateByte l q := by
  rcases hit with frame|stack|work|state
  · exact .inl frame
  · exact .inr (.inl (.inl stack))
  · exact .inr (.inl (.inr (.inr (.inr (.inr (.inr (.inl work)))))))
  · exact .inr (.inl (.inr (.inr (.inr (.inr (.inl state))))))

theorem local_private {read write} (g : Boundary c) {es} (run : Execution c es t)
    (peer : Compatible l code read write) :
    ∀ op ∈ locals es, SendMessage.RISCV64.Fetches op (fun q => ¬ write q) ∧
      Covers (fun q => ¬ write q) op.read ∧ Covers (fun q => ¬read q ∧ ¬write q) op.write := by
  intro op used
  have safe := (local_safe g.env run).member used
  have avoid (q) (h : localByte l q) := peer.separate q (owned h)
  exact ⟨fun f hf n hn => peer.shared _ (g.env.origin.image _ (safe.fetch f hf n hn)),
    safe.read.inside.map (fun q h => (avoid q h).2),safe.write.inside.map avoid⟩

theorem local_mapped (g : Boundary c) {es} (run : Execution c es t) :
    ∀ op ∈ locals es, SendMessage.RISCV64.Fetches op p.executable ∧
      Covers p.readable op.read ∧ Covers p.writable op.write := by
  intro op used
  have safe := (local_safe g.env run).member used
  exact ⟨fun f hf n hn => g.fetch _ (safe.fetch f hf n hn),
    safe.read.inside.map (fun q h => (g.data q h).1),
    safe.write.inside.map (fun q h => (g.data q h).2)⟩

end Discv5.Timers.RISCV64
