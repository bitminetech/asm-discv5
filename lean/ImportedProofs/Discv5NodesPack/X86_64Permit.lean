import ImportedProofs.Discv5NodesPack.X86_64RecSafe
import ImportedProofs.Discv5NodesPack.Permissions

namespace Discv5.NodesPack.X86_64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}


open PacketEncode.X86_64 (fixedRegs)

variable {n k : Nat} {j : Site} {R : Request} {I : Input}
variable {auth : MsgFinish.X86_64.Authority}
variable {c : Driver l code R I}

open SendMessage (Covers Every)

structure Boundary (auth : MsgFinish.X86_64.Authority) (c : Driver l code R I) (initial : Cpu) (flag : Word) : Prop where
  env : Entry auth c initial flag
  fetch : ∀ q, (callerCode initial).Contains q → auth.executable q
  data : ∀ q, localByte l q → auth.readable q ∧ auth.writable q

def Event.wrapper : Event → List Access
  | .body xs => xs
  | .inspect xs _ zs => xs ++ zs
  | .send xs _ => xs

def locals (es : List Event) := es.flatMap Event.wrapper

theorem checked_ops (o : Start l I R flag code initial) {op e} (run : Audit auth c initial op s e t) :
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

theorem local_safe (g : Entry auth c initial flag) {es} (run : Execution c initial flag es t) :
    Every (Authorized l (callerCode initial).Contains) (locals es) := by
  suffices aux : ∀ xs (s t : Cpu) es, Chain (Audit auth c initial) xs s es t →
      Every (Authorized l (callerCode initial).Contains) (locals es) from
    aux _ _ _ _ (g.complete.2 _ _ run).1
  intro xs s t es chain
  induction chain with
  | nil => exact .nil
  | cons one _ ih => exact (checked_ops g.origin one).append ih

theorem owned {q : Address} (hit : localByte l q) : privateByte l q :=
  hit.elim Or.inl fun h => h.elim private_stack (fun v => .inr (NodesSend.private_scratch v))

theorem local_private {read write} (g : Boundary auth c initial flag) {es} (run : Execution c initial flag es t)
    (peer : Compatible l code read write) :
    ∀ op ∈ locals es, SendMessage.X86_64.Fetches op (fun q => ¬ write q) ∧
      Covers (fun q => ¬ write q) op.read ∧ Covers (fun q => ¬read q ∧ ¬write q) op.write := by
  intro op used
  have safe := (local_safe g.env run).member used
  have avoid (q) (h : localByte l q) := peer.separate q (owned h)
  exact ⟨fun n hn => peer.shared _ (g.env.origin.image _ (safe.fetch n hn)),
    safe.read.inside.map (fun q h => (avoid q h).2),safe.write.inside.map avoid⟩

theorem local_mapped (g : Boundary auth c initial flag) {es} (run : Execution c initial flag es t) :
    ∀ op ∈ locals es, SendMessage.X86_64.Fetches op auth.executable ∧
      Covers auth.readable op.read ∧ Covers auth.writable op.write := by
  intro op used
  have safe := (local_safe g.env run).member used
  exact ⟨fun n hn => g.fetch _ (safe.fetch n hn),
    safe.read.inside.map (fun q h => (g.data q h).1),
    safe.write.inside.map (fun q h => (g.data q h).2)⟩

end Discv5.NodesPack.X86_64
