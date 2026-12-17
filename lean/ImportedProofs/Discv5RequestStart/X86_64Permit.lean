import ImportedProofs.Discv5Reply.Permissions
import ImportedProofs.Discv5RequestStart.X86_64Check
namespace Discv5.RequestStart.X86_64
open RequestDispatch
open Reply (upper)
open RequestDispatch.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {a : Args} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {j : Fin 32}

variable {c : Driver l i a code initial}

open Reply (Compatible privateByte)
open SendMessage (Covers Every)

structure Boundary (auth : MsgFinish.X86_64.Authority) (c : Driver l i a code initial) : Prop where
  env : Entry auth c
  fetch : ∀ q, (callerCode initial).Contains q → auth.executable q
  data : ∀ q, localByte l q → auth.readable q ∧ auth.writable q

def Event.wrapper : Event → List Access
  | .body xs => xs
  | .clear xs _ => xs
  | .node xs _ => xs
  | .message xs _ => xs
  | .send xs _ => xs
  | .nonce xs _ => xs

def locals (es : List Event) := es.flatMap Event.wrapper

theorem checked_ops (o : Start l i a code initial) {op e x y}
    (edge : Edge l (byteView initial.mem) x op y) (run : Audit auth c op s e t) :
    Every (Authorized l (callerCode initial).Contains) e.wrapper := by
  cases run with
  | @body _ _ part _ =>
    cases part with
    | enter => exact checked_enter o
    | test k =>
      cases edge with
      | skip j _ => exact checked_test o j
      | choose j _ => exact checked_test o j
    | advance => exact checked_advance o
    | fill j => exact checked_fill o j
    | full => exact checked_full o
    | found => exact checked_found o
  | clear => exact checked_clear o
  | node => exact checked_node o
  | message => exact checked_message o
  | send => exact checked_send o
  | nonce => exact checked_nonce o

theorem local_safe (g : Entry auth c) {es} (run : Execution c es t) :
    Every (Authorized l (callerCode initial).Contains) (locals es) := by
  suffices aux : ∀ xs (s t : Cpu) es x y, Path (Edge l (byteView initial.mem)) x xs y →
      Chain (Audit auth c) xs s es t →
      Every (Authorized l (callerCode initial).Contains) (locals es) from
    aux _ _ _ _ _ _ (program_path l (byteView initial.mem)) (g.complete.2 _ _ run).1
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

theorem local_private {read write} (g : Boundary auth c) {es} (run : Execution c es t)
    (peer : Compatible l code read write) :
    ∀ op ∈ locals es, SendMessage.X86_64.Fetches op (fun q => ¬ write q) ∧
      Covers (fun q => ¬ write q) op.read ∧ Covers (fun q => ¬read q ∧ ¬write q) op.write := by
  intro op used
  have safe := (local_safe g.env run).member used
  have avoid (q) (h : localByte l q) := peer.separate q (owned h)
  exact ⟨fun n hn => peer.shared _ (g.env.origin.image _ (safe.fetch n hn)),
    safe.read.inside.map (fun q h => (avoid q h).2),safe.write.inside.map avoid⟩

theorem local_mapped (g : Boundary auth c) {es} (run : Execution c es t) :
    ∀ op ∈ locals es, SendMessage.X86_64.Fetches op auth.executable ∧
      Covers auth.readable op.read ∧ Covers auth.writable op.write := by
  intro op used
  have safe := (local_safe g.env run).member used
  exact ⟨fun n hn => g.fetch _ (safe.fetch n hn),
    safe.read.inside.map (fun q h => (g.data q h).1),
    safe.write.inside.map (fun q h => (g.data q h).2)⟩


end Discv5.RequestStart.X86_64
