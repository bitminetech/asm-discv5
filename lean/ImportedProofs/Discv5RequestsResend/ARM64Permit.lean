import ImportedProofs.Discv5Reply.Permissions
import ImportedProofs.Discv5RequestsResend.ARM64Check
namespace Discv5.RequestsResend.ARM64
open RequestDispatch
open Reply (upper)
open RequestDispatch.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {a : Fin 32} {code : Address → Prop}
variable {initial s t : State}
variable {j : Fin 32}

variable {c : Driver l i a code initial}

open Reply (Compatible privateByte)
open SendMessage (Covers Every)

structure Boundary (c : Driver l i a code initial) : Prop where
  env : Entry c
  fetch : ∀ q, (callerCode initial).Contains q → (fun q => initial.mem.canExec q 1 = true) q
  data : ∀ q, localByte l q → (fun q => initial.mem.canRead q 1 = true) q ∧ (fun q => initial.mem.canWrite q 1 = true) q

def Event.wrapper : Event → List Access
  | .body xs => xs
  | .node xs _ => xs
  | .endpoint xs _ => xs
  | .message xs _ => xs
  | .send xs _ => xs
  | .nonce xs _ => xs

def locals (es : List Event) := es.flatMap Event.wrapper

theorem checked_ops (o : Start l i a code initial) {op e x y}
    (_edge : Edge l initial.mem a x op y) (run : Audit c op s e t) :
    Every (Authorized l (callerCode initial).Contains) e.wrapper := by
  cases run with
  | @body _ _ part _ _ =>
    cases part with
    | enter => exact checked_enter o
    | self => exact checked_self o
    | test j => exact checked_test o j
    | nodeResult => exact checked_nodeResult o
    | endpointResult => exact checked_endpointResult o
    | refresh j => exact checked_refresh o j
    | advance => exact checked_advance o
    | leave => exact checked_leave o
  | node => exact checked_node o
  | endpoint => exact checked_endpoint o
  | message => exact checked_message o
  | send => exact checked_send o
  | nonce => exact checked_nonce o

theorem local_safe (g : Entry c) {es} (run : Execution c es t) :
    Every (Authorized l (callerCode initial).Contains) (locals es) := by
  suffices aux : ∀ xs (s t : State) es x y, Path (Edge l initial.mem a) x xs y →
      Chain (Audit c) xs s es t →
      Every (Authorized l (callerCode initial).Contains) (locals es) from
    aux _ _ _ _ _ _ (program_path l initial.mem a) (g.complete.2 _ _ run).1
  intro xs s t es x y path chain
  induction chain generalizing x with
  | nil => exact .nil
  | cons one _ ih =>
    cases path with
    | cons edge tail => exact (checked_ops g.origin edge one).append (ih _ tail)

theorem owned {q : Address} (hit : localByte l q) : privateByte l q := by
  rcases hit with frame|stack|work|state
  · exact .inl frame
  · exact .inr (.inl stack)
  · exact .inr (.inr (.inr (.inl work)))
  · exact .inr (.inr (.inl state))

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


end Discv5.RequestsResend.ARM64
