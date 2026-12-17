import ImportedProofs.Discv5NodesPack.ARM64RecSafe
import ImportedProofs.Discv5NodesPack.Permissions

namespace Discv5.NodesPack.ARM64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : State}


open PacketEncode.ARM64 (fixedRegs)

variable {n k : Nat} {j : Site} {R : Request} {I : Input}
variable {c : Driver l code R I}

open SendMessage (Covers Every)

structure Boundary (c : Driver l code R I) (initial : State) (flag : Word) : Prop where
  env : Entry c initial flag
  fetch : ∀ q, (callerCode initial).Contains q → (fun q => initial.mem.canExec q 1 = true) q
  data : ∀ q, localByte l q → (fun q => initial.mem.canRead q 1 = true) q ∧ (fun q => initial.mem.canWrite q 1 = true) q

def Event.wrapper : Event → List Access
  | .body xs => xs
  | .inspect xs _ zs => xs ++ zs
  | .send xs _ => xs

def locals (es : List Event) := es.flatMap Event.wrapper

theorem checked_ops (o : Start l I R flag code initial) {op e} (run : Audit c initial op s e t) :
    Every (Authorized l (callerCode initial).Contains) e.wrapper := by
  cases run with
  | @body _ _ part _ =>
    cases part with
    | enter => exact checked_enter o
    | beginGroup => exact checked_beginGroup o
    | atEnd => exact checked_atEnd o
    | count => exact checked_count o
    | «repeat» => exact checked_repeat o
    | finish => exact checked_finish o
  | @inspect _ _ _ _ j _ ok _ fit _ _ _ _ _ _ _ =>
    apply (checked_read o fit).append
    cases ok
    · exact checked_rejected o
    · exact checked_accepted o
  | send => exact checked_emit o

theorem local_safe (g : Entry c initial flag) {es} (run : Execution c initial flag es t) :
    Every (Authorized l (callerCode initial).Contains) (locals es) := by
  suffices aux : ∀ xs (s t : State) es, Chain (Audit c initial) xs s es t →
      Every (Authorized l (callerCode initial).Contains) (locals es) from
    aux _ _ _ _ (g.complete.2 _ _ run).1
  intro xs s t es chain
  induction chain with
  | nil => exact .nil
  | cons one _ ih => exact (checked_ops g.origin one).append ih

theorem owned {q : Address} (hit : localByte l q) : privateByte l q :=
  hit.elim Or.inl fun h => h.elim private_stack (fun v => .inr (NodesSend.private_scratch v))

theorem local_private {read write} (g : Boundary c initial flag) {es} (run : Execution c initial flag es t)
    (peer : Compatible l code read write) :
    ∀ op ∈ locals es, SendMessage.ARM64.Fetches op (fun q => ¬ write q) ∧
      Covers (fun q => ¬ write q) op.read ∧ Covers (fun q => ¬read q ∧ ¬write q) op.write := by
  intro op used
  have safe := (local_safe g.env run).member used
  have avoid (q) (h : localByte l q) := peer.separate q (owned h)
  exact ⟨fun n hn => peer.shared _ (g.env.origin.image _ (safe.fetch n hn)),
    safe.read.inside.map (fun q h => (avoid q h).2),safe.write.inside.map avoid⟩

theorem local_mapped (g : Boundary c initial flag) {es} (run : Execution c initial flag es t) :
    ∀ op ∈ locals es, SendMessage.ARM64.Fetches op (fun q => initial.mem.canExec q 1 = true) ∧
      Covers (fun q => initial.mem.canRead q 1 = true) op.read ∧ Covers (fun q => initial.mem.canWrite q 1 = true) op.write := by
  intro op used
  have safe := (local_safe g.env run).member used
  exact ⟨fun n hn => g.fetch _ (safe.fetch n hn),
    safe.read.inside.map (fun q h => (g.data q h).1),
    safe.write.inside.map (fun q h => (g.data q h).2)⟩

end Discv5.NodesPack.ARM64
