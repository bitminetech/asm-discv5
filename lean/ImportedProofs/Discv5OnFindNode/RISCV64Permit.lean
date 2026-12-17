import ImportedProofs.Discv5OnFindNode.RISCV64Access
noncomputable section

namespace Discv5.OnFindNode.RISCV64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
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

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {n j : Nat} {q : Address}

open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords)
open NodesSend (selectorAt)

variable {ds : List Nat} {ys : List Selector} {v : Word} {z : Item} {dist : Nat}

variable {c : Driver p base l i d code initial}

open SendMessage (Covers Every)

structure Boundary (c : Driver p base l i d code initial) : Prop where
  env : Entry c
  fetch : ∀ q, (callerCode base).Contains q → p.executable q
  data : ∀ q, localByte l q → p.readable q ∧ p.writable q

def Event.wrapper : Event → List Access
  | .body xs => xs
  | .field xs _ => xs
  | .item xs _ => xs
  | .distance xs _ => xs
  | .measure xs _ => xs
  | .send xs _ => xs

def locals (es : List Event) := es.flatMap Event.wrapper

theorem checked_ops (o : Start p base l i d code initial) {op e}
    (run : Audit c op s e t) (within : InRange l i op) :
    Every (Authorized l (callerCode base).Contains) e.wrapper := by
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
    Every (Authorized l (callerCode base).Contains) (locals es) := by
  have chain := (g.ranges run).1
  suffices aux : ∀ xs s es t, Chain (fun op s e t => Audit c op s e t ∧ InRange l i op)
      xs s es t → Every (Authorized l (callerCode base).Contains) (locals es) from aux _ _ _ _ chain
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


end Discv5.OnFindNode.RISCV64
