import ImportedProofs.Discv5NodesPack.RISCV64RecSafe
import ImportedProofs.Discv5NodesPack.Permissions

noncomputable section

namespace Discv5.NodesPack.RISCV64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}


open PacketEncode.RISCV64 (fixedRegs)

variable {n k : Nat} {j : SiteIndex} {R : Request} {I : Input}
variable {c : Driver p l code R I}

open SendMessage (Covers Every)

structure Boundary (base : Address) (c : Driver p l code R I) (initial : Machine) (flag : Word) : Prop where
  env : Entry base c initial flag
  fetch : ∀ q, (callerCode base).Contains q → p.executable q
  data : ∀ q, localByte l q → p.readable q ∧ p.writable q

def Event.wrapper : Event → List Access
  | .body xs => xs
  | .inspect xs _ zs => xs ++ zs
  | .send xs _ => xs

def locals (es : List Event) := es.flatMap Event.wrapper

theorem checked_ops (o : Start p base l I R flag code initial) {op e} (run : Audit base c initial op s e t) :
    Every (Authorized l (callerCode base).Contains) e.wrapper := by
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

theorem local_safe (g : Entry base c initial flag) {es} (run : Execution base c initial flag es t) :
    Every (Authorized l (callerCode base).Contains) (locals es) := by
  suffices aux : ∀ xs (s t : Machine) es, Chain (Audit base c initial) xs s es t →
      Every (Authorized l (callerCode base).Contains) (locals es) from
    aux _ _ _ _ (g.complete.2 _ _ run).1
  intro xs s t es chain
  induction chain with
  | nil => exact .nil
  | cons one _ ih => exact (checked_ops g.origin one).append ih

theorem owned {q : Address} (hit : localByte l q) : privateByte l q :=
  hit.elim Or.inl fun h => h.elim private_stack (fun v => .inr (NodesSend.private_scratch v))

theorem local_private {read write} (g : Boundary base c initial flag) {es} (run : Execution base c initial flag es t)
    (peer : Compatible l code read write) :
    ∀ op ∈ locals es, SendMessage.RISCV64.Fetches op (fun q => ¬ write q) ∧
      Covers (fun q => ¬ write q) op.read ∧ Covers (fun q => ¬read q ∧ ¬write q) op.write := by
  intro op used
  have safe := (local_safe g.env run).member used
  have avoid (q) (h : localByte l q) := peer.separate q (owned h)
  exact ⟨fun f hf n hn => peer.shared _ (g.env.origin.image _ (safe.fetch f hf n hn)),
    safe.read.inside.map (fun q h => (avoid q h).2),safe.write.inside.map avoid⟩

theorem local_mapped (g : Boundary base c initial flag) {es} (run : Execution base c initial flag es t) :
    ∀ op ∈ locals es, SendMessage.RISCV64.Fetches op p.executable ∧
      Covers p.readable op.read ∧ Covers p.writable op.write := by
  intro op used
  have safe := (local_safe g.env run).member used
  exact ⟨fun f hf n hn => g.fetch _ (safe.fetch f hf n hn),
    safe.read.inside.map (fun q h => (g.data q h).1),
    safe.write.inside.map (fun q h => (g.data q h).2)⟩

end Discv5.NodesPack.RISCV64
