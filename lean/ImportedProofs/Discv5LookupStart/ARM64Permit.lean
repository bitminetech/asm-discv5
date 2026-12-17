import ImportedProofs.Discv5LookupStart.ARM64Check
namespace Discv5.LookupStart.ARM64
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

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

variable {c : Driver l i book d code initial}

open SendMessage (Covers Every)

structure Boundary (c : Driver l i book d code initial) : Prop where
  env : Entry c
  fetch : ∀ q, (callerCode initial).Contains q → (fun q => initial.mem.canExec q 1 = true) q
  data : ∀ q, localByte l q → (fun q => initial.mem.canRead q 1 = true) q ∧ (fun q => initial.mem.canWrite q 1 = true) q

def Event.wrapper : Event → List Access
  | .body xs => xs
  | .clear xs _ => xs
  | .copy xs _ => xs
  | .insert xs _ => xs
  | .advance xs _ => xs
  | .done xs _ => xs

def locals (es : List Event) := es.flatMap Event.wrapper

theorem checked_ops (o : Start l i book d code initial) {op e x y}
    (edge : Edge i x op y) (run : Audit c op s e t) :
    Every (Authorized l (callerCode initial).Contains) e.wrapper := by
  cases edge with
  | enter => cases run; exact checked_enter o
  | skip j _ => cases run; exact checked_inspect o j
  | advance j => cases run; exact checked_advance o
  | done _ => cases run; exact checked_done o
  | full => cases run; exact checked_full o
  | found j _ => cases run; exact checked_inspect o j
  | clear j => cases run; exact checked_clear o
  | copy j => cases run; exact checked_copy o
  | activate j => cases run; exact checked_activate o j
  | empty j n bound _ => cases run; exact checked_member o bound
  | member j n bound _ => cases run; exact checked_member o bound
  | insert j n _ _ => cases run; exact checked_insert o
  | step j n _ => cases run; exact checked_step o
  | launch j => cases run; exact checked_launch o
  | leave => cases run; exact checked_leave o

theorem local_safe (g : Entry c) {es} (run : Execution c es t) :
    Every (Authorized l (callerCode initial).Contains) (locals es) := by
  have chain := (g.complete.2 _ _ run).1
  suffices aux : ∀ xs s es t, Chain (Audit c) xs s es t →
      ∀ x y, Path (Edge i) x xs y → Every (Authorized l (callerCode initial).Contains) (locals es) from
    aux _ _ _ _ chain _ _ (program_path i)
  intro xs s es t path
  induction path with
  | nil => exact fun _ _ _ => .nil
  | cons one _ ih =>
    intro x y routePath
    cases routePath with
    | cons edge rest => exact (checked_ops g.origin edge one).append (ih _ _ rest)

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


end Discv5.LookupStart.ARM64
