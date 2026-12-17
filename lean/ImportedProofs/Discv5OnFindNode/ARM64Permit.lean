import ImportedProofs.Discv5OnFindNode.ARM64Access
namespace Discv5.OnFindNode.ARM64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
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

open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords)
open NodesSend (selectorAt)

variable {ds : List Nat} {ys : List Selector} {v : Word} {z : Item} {dist : Nat}

variable {c : Driver l i d code initial}

open SendMessage (Covers Every)

structure Boundary (c : Driver l i d code initial) : Prop where
  env : Entry c
  fetch : ∀ q, (callerCode initial).Contains q → (fun q => initial.mem.canExec q 1 = true) q
  data : ∀ q, localByte l q → (fun q => initial.mem.canRead q 1 = true) q ∧ (fun q => initial.mem.canWrite q 1 = true) q

def Event.wrapper : Event → List Access
  | .body xs => xs
  | .field xs _ => xs
  | .item xs _ => xs
  | .distance xs _ => xs
  | .measure xs _ => xs
  | .send xs _ => xs

def locals (es : List Event) := es.flatMap Event.wrapper

theorem checked_ops (o : Start l i d code initial) {op e}
    (run : Audit c op s e t) (within : InRange l i op) :
    Every (Authorized l (callerCode initial).Contains) e.wrapper := by
  cases run with
  | @body _ _ part =>
    cases part with
    | enter => exact checked_enter o
    | present => exact checked_present o
    | kind => exact checked_kind o within
    | parse => exact checked_parse o within
    | inspect => exact checked_inspect o
    | decode => exact checked_decode o
    | range => exact checked_range o
    | capacity n => exact checked_capacity o n
    | probe n => exact checked_probe o n
    | compare n => exact checked_compare o within
    | advance => exact checked_advance o
    | insert n => exact checked_insert o within
    | beginSelect => exact checked_beginSelect o
    | results => exact checked_results o
    | room => exact checked_room o
    | next n => exact checked_next o within
    | self n => exact checked_self o within
    | remote => exact checked_remote o
    | slotRoom => exact checked_slotRoom o
    | marker j => exact checked_marker o within
    | live j => exact checked_live o within
    | matchId => exact checked_matchId o
    | put n => exact checked_put o within
    | step => exact checked_step o
    | done => exact checked_done o
    | leave => exact checked_leave o
  | field => exact checked_field o
  | item => exact checked_item o within
  | distance => exact checked_distance o
  | measure => exact checked_measure o
  | send => exact checked_send o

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
  rcases hit with frame|stack|work|state
  · exact .inl frame
  · exact .inr (.inl stack)
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl work))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl state)))))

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


end Discv5.OnFindNode.ARM64
