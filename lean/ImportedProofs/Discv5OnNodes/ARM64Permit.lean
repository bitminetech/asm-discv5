import ImportedProofs.Discv5OnNodes.ARM64Windows

noncomputable section
namespace Discv5.OnNodes.ARM64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {n j : Nat} {q : Address}

open OnAddNode.ARM64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : NodesRecord.ARM64.Binding} {x : Item}

variable {c : Driver l i d code initial}

open OnPong (Compatible privateByte)
open SendMessage (Covers Every)

structure Boundary (c : Driver l i d code initial) : Prop where
  env : Entry c
  fetch : ∀ q, (callerCode initial).Contains q → (fun q => initial.mem.canExec q 1 = true) q
  data : ∀ q, localByte l q → (fun q => initial.mem.canRead q 1 = true) q ∧ (fun q => initial.mem.canWrite q 1 = true) q

def Event.wrapper : Event → List Access
  | .body xs => xs
  | .totalField xs _ => xs
  | .totalItem xs _ => xs
  | .loadId xs _ => xs
  | .identify xs _ => xs
  | .recordsField xs _ => xs
  | .visit xs _ _ _ => xs
  | .retire xs _ => xs

def locals (es : List Event) := es.flatMap Event.wrapper

theorem checked_ops (o : Start l i d code initial) {op e}
    (run : Audit c op s e t) (within : InRange l i op) :
    Every (Authorized l (callerCode initial).Contains) e.wrapper := by
  cases run with
  | @body _ _ part =>
    cases part with
    | enter => exact checked_enter o
    | idSize => exact checked_idSize o
    | totalTest => exact checked_totalTest o
    | saveCount => exact checked_saveCount o
    | present => exact checked_present o
    | kind => exact checked_kind o within
    | saveRoot => exact checked_saveRoot o
    | matchTest => exact checked_matchTest o
    | select => exact checked_select o within
    | activate => exact checked_activate o within
    | prepare => exact checked_prepare o within
    | inspect => exact checked_inspect o
    | advance => exact checked_advance o within
    | again => exact checked_again o
    | known => exact checked_known o within
    | setLimit => exact checked_setLimit o within
    | increase => exact checked_increase o within
    | afterEnd => exact checked_afterEnd o
    | extend => exact checked_extend o within
    | leave => exact checked_leave o
  | totalField => exact checked_totalField o
  | totalItem => exact checked_totalItem o
  | recordsField => exact checked_recordsField o
  | loadId => exact checked_loadId o
  | identify => exact checked_identify o
  | visit => exact checked_visit o
  | retire => exact checked_retire o

theorem local_safe (g : Entry c) {es} (run : Execution c es t) :
    Every (Authorized l (callerCode initial).Contains) (locals es) := by
  have chain := (g.ranges run).1
  suffices aux : ∀ xs s es t, Chain (fun op s e t => Audit c op s e t ∧ InRange l i op)
      xs s es t → Every (Authorized l (callerCode initial).Contains) (locals es) from aux _ _ _ _ chain
  intro xs s es t path
  induction path with
  | nil => exact .nil
  | cons one _ ih =>
    exact (checked_ops g.origin one.1 one.2).append ih

theorem owned {q : Address} (hit : localByte l q) : privateByte l q := by
  rcases hit with frame|stack|data
  · exact .inl frame
  · exact .inr (.inl (.inl stack))
  · exact .inr (.inl (.inr (.inr (.inr (.inr data)))))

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


end Discv5.OnNodes.ARM64
