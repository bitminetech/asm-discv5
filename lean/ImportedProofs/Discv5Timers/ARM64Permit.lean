import ImportedProofs.Discv5Timers.Ownership
import ImportedProofs.Discv5Timers.ARM64Reads
import ImportedProofs.Discv5Timers.ARM64Access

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

open SendMessage (Every)

open SendMessage (Covers)

structure Boundary (c : Driver l i b allocated code initial) : Prop where
  env : Entry c
  fetch : ∀ q, (callerCode initial).Contains q → (fun q => initial.mem.canExec q 1 = true) q
  data : ∀ q, localByte l q → (fun q => initial.mem.canRead q 1 = true) q ∧ (fun q => initial.mem.canWrite q 1 = true) q

def locals (es : List Event) := es.flatMap Event.wrapper

theorem permitted (o : Start l i b allocated code initial) (within : InBounds op) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l.scratch.base l.state i op) := by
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

theorem checked_ops (o : Start l i b allocated code initial) {e} (within : InBounds op) (run : Audit c op s e t) :
    Every (Authorized l (callerCode initial).Contains) e.wrapper := by
  cases run <;> exact permitted o within

theorem local_safe (g : Entry c) {es} (run : Execution c es t) :
    Every (Authorized l (callerCode initial).Contains) (locals es) := by
  have chain := (g.complete.2 _ _ run).1
  suffices aux : ∀ xs s es t, Chain (Audit c) xs s es t →
      (∀ op ∈ xs, InBounds op) → Every (Authorized l (callerCode initial).Contains) (locals es) from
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
    ∀ op ∈ locals es, SendMessage.ARM64.Fetches op (fun q => ¬ write q) ∧
      Covers (fun q => ¬ write q) op.read ∧ Covers (fun q => ¬read q ∧ ¬write q) op.write := by
  intro op used
  have safe := (local_safe g.env run).member used
  have avoid (q) (h : localByte l q) := peer.separate q (owned h)
  exact ⟨fun n hn => peer.shared _ (g.env.origin.image _ (safe.fetch n hn)),
    safe.read.inside.map (fun q h => (avoid q h).2),safe.write.inside.map avoid⟩

theorem local_mapped (g : Boundary c) {es} (run : Execution c es t) :
    ∀ op ∈ locals es, SendMessage.ARM64.Fetches op (fun q => initial.mem.canExec q 1 = true) ∧
      Covers (fun q => initial.mem.canRead q 1 = true) op.read ∧ Covers (fun q => initial.mem.canWrite q 1 = true) op.write := by
  intro op used
  have safe := (local_safe g.env run).member used
  exact ⟨fun n hn => g.fetch _ (safe.fetch n hn),
    safe.read.inside.map (fun q h => (g.data q h).1),
    safe.write.inside.map (fun q h => (g.data q h).2)⟩

end Discv5.Timers.ARM64
