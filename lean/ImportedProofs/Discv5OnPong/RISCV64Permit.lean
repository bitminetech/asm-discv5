import ImportedProofs.Discv5OnPong.RISCV64Access
noncomputable section

namespace Discv5.OnPong.RISCV64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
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

variable {c : Driver p base l i d code initial}

open SendMessage (Covers Every)

structure Boundary (c : Driver p base l i d code initial) : Prop where
  env : Entry c
  fetch : ∀ q, (callerCode base).Contains q → p.executable q
  data : ∀ q, localByte l q → p.readable q ∧ p.writable q

def Event.wrapper : Event → List Access
  | .body xs => xs
  | .seqField xs _ => xs
  | .seqItem xs _ => xs
  | .loadId xs _ => xs
  | .identify xs _ => xs
  | .ipField xs _ => xs
  | .portField xs _ => xs
  | .portItem xs _ => xs
  | .reserve xs _ => xs
  | .copyIP xs _ => xs
  | .copyId xs _ => xs
  | .retire xs _ => xs
  | .find xs _ => xs
  | .request xs _ => xs

def locals (es : List Event) := es.flatMap Event.wrapper

theorem checked_ops (o : Start p base l i d code initial) {op e}
    (run : Audit c op s e t) (within : InRange l i d op) :
    Every (Authorized l (callerCode base).Contains) e.wrapper := by
  cases run with
  | @body _ _ part =>
    cases part with
    | enter => exact checked_enter o
    | idSize => exact checked_idSize o
    | seqTest => exact checked_seqTest o
    | saveSeq => exact checked_saveSeq o
    | matchTest => exact checked_matchTest o
    | saveRequest => exact checked_saveRequest o
    | ipTest => exact checked_ipTest o
    | ipKind => exact checked_ipKind o within
    | four => exact checked_four o within
    | sixteen => exact checked_sixteen o
    | portTest => exact checked_portTest o
    | portBound => exact checked_portBound o
    | room => exact checked_room o
    | writePort => exact checked_writePort o within
    | version => exact checked_version o within
    | payload => exact checked_payload o within
    | findTest => exact checked_findTest o
    | compare => exact checked_compare o within
    | leave => exact checked_leave o
  | seqField => exact checked_seqField o
  | seqItem => exact checked_seqItem o
  | loadId => exact checked_loadId o
  | identify => exact checked_identify o
  | ipField => exact checked_ipField o
  | portField => exact checked_portField o
  | portItem => exact checked_portItem o
  | reserve => exact checked_reserve o
  | copyIP => exact checked_copyIP o
  | copyId => exact checked_copyId o
  | retire => exact checked_retire o
  | find => exact checked_find o
  | request => exact checked_request o

theorem local_safe (g : Entry c) {es} (run : Execution c es t) :
    Every (Authorized l (callerCode base).Contains) (locals es) := by
  have chain := (g.ranges run).1
  suffices aux : ∀ xs s es t, Chain (fun op s e t => Audit c op s e t ∧ InRange l i d op)
      xs s es t → Every (Authorized l (callerCode base).Contains) (locals es) from aux _ _ _ _ chain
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


end Discv5.OnPong.RISCV64
