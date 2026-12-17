import ImportedProofs.Discv5RequestEnd.ARM64Access
namespace Discv5.RequestEnd.ARM64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.ARM64
open SendMessage (Layout)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

variable {c : Driver l i book d code initial}

open LookupStart (privateByte Compatible)
open SendMessage (Covers Every)

structure Boundary (c : Driver l i book d code initial) : Prop where
  env : Entry c
  fetch : ∀ q, (callerCode initial).Contains q → (fun q => initial.mem.canExec q 1 = true) q
  data : ∀ q, localByte l q → (fun q => initial.mem.canRead q 1 = true) q ∧ (fun q => initial.mem.canWrite q 1 = true) q

def Event.wrapper : Event → List Access
  | .body xs => xs
  | .find xs _ => xs
  | .remove xs _ => xs
  | .search xs _ => xs
  | .advance xs _ => xs

def locals (es : List Event) := es.flatMap Event.wrapper

theorem checked_ops (o : Start l i book d code initial) {op e}
    (within : InRange i op) (run : Audit c op s e t) :
    Every (Authorized l (callerCode initial).Contains) e.wrapper := by
  cases run with
  | @body _ _ part =>
    cases part with
    | enter => exact checked_enter o
    | dispatch => exact checked_dispatch o
    | check => exact checked_check o
    | capture => exact checked_capture o within
    | good => exact checked_good o within
    | bad => exact checked_bad o within
    | removed => exact checked_removed o
    | lookup => exact checked_lookup o
    | locate => exact checked_locate o
    | found => exact checked_found o
    | respond => exact checked_respond o within
    | leave => exact checked_leave o
  | find => exact checked_find o
  | remove => exact checked_remove o
  | search => exact checked_search o
  | advance => exact checked_advance o

theorem local_safe (g : Entry c) {es} (run : Execution c es t) :
    Every (Authorized l (callerCode initial).Contains) (locals es) := by
  have chain := (g.complete.2 _ _ run).1
  suffices aux : ∀ xs s es t, Chain (Audit c) xs s es t →
      (∀ op ∈ xs, InRange i op) → Every (Authorized l (callerCode initial).Contains) (locals es) from
    aux _ _ _ _ chain (range_route i)
  intro xs s es t path
  induction path with
  | nil => exact fun _ => .nil
  | cons one _ ih =>
    intro within
    exact (checked_ops g.origin (within _ (.head _)) one).append (ih (fun op h => within op (.tail _ h)))

theorem owned {q : Address} (hit : localByte l q) : privateByte l q := by
  rcases hit with frame|stack|work|state
  · exact .inl frame
  · exact .inr (.inl stack)
  · exact .inr (.inr (.inr (.inr (.inr (.inl work)))))
  · exact .inr (.inr (.inr (.inr (.inl state))))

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


end Discv5.RequestEnd.ARM64
