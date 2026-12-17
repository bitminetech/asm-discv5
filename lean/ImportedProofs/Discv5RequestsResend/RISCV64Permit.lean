import ImportedProofs.Discv5Reply.Permissions
import ImportedProofs.Discv5RequestsResend.RISCV64Check
noncomputable section

namespace Discv5.RequestsResend.RISCV64
open RequestDispatch
open Reply (upper)
open RequestDispatch.RISCV64
open SendMessage (Layout Input Word)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {a : Fin 32} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {j : Fin 32}

variable {c : Driver p base l i a code initial}

open Reply (Compatible privateByte)
open SendMessage (Covers Every)

structure Boundary (c : Driver p base l i a code initial) : Prop where
  env : Entry c
  fetch : ∀ q, (callerCode base).Contains q → p.executable q
  data : ∀ q, localByte l q → p.readable q ∧ p.writable q

def Event.wrapper : Event → List Access
  | .body xs => xs
  | .node xs _ => xs
  | .endpoint xs _ => xs
  | .message xs _ => xs
  | .send xs _ => xs
  | .nonce xs _ => xs

def locals (es : List Event) := es.flatMap Event.wrapper

theorem checked_ops (o : Start p base l i a code initial) {op e x y}
    (_edge : Edge l (ramView p initial) a x op y) (run : Audit c op s e t) :
    Every (Authorized l (callerCode base).Contains) e.wrapper := by
  cases run with
  | @body _ _ part _ =>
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
    Every (Authorized l (callerCode base).Contains) (locals es) := by
  suffices aux : ∀ xs (s t : Machine) es x y, Path (Edge l (ramView p initial) a) x xs y →
      Chain (Audit c) xs s es t →
      Every (Authorized l (callerCode base).Contains) (locals es) from
    aux _ _ _ _ _ _ (program_path l (ramView p initial) a) (g.complete.2 _ _ run).1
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


end Discv5.RequestsResend.RISCV64
