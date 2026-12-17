import ImportedProofs.Discv5RequestsResend.RISCV64Cost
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

inductive ChildSafety (c : Driver p base l i a code initial) :
    RequestsResend.Op → Machine → Event → Machine → Prop where
  | body {s t part xs} : ChildSafety c (.body part) s (.body xs) t
  | node {s u t j xs ys}
      (en : Requirements.ByteEqual.RISCV64.Entry (view p u) u)
      (run : Requirements.ByteEqual.RISCV64.Completed u t ys)
      (reads : ∀ q ∈ ys.filterMap Model.ByteEqual.RISCV64.Observation.data,
        Requirements.ByteEqual.RISCV64.DataAuthorized u q ∧ (view p u).readable q)
      (fetch : ∀ e ∈ ys, ∀ (g : Address × Nat), g ∈ e.fetches →
        Span (Requirements.ByteEqual.RISCV64.codeExtent u) g.1 g.2 ∧
          ∀ i < g.2, (view p u).executable (g.1 + BitVec.ofNat 64 i)) :
      ChildSafety c (.node j) s (.node xs ys) t
  | endpoint {s u t j xs ys}
      (en : Requirements.ByteEqual.RISCV64.Entry (view p u) u)
      (run : Requirements.ByteEqual.RISCV64.Completed u t ys)
      (reads : ∀ q ∈ ys.filterMap Model.ByteEqual.RISCV64.Observation.data,
        Requirements.ByteEqual.RISCV64.DataAuthorized u q ∧ (view p u).readable q)
      (fetch : ∀ e ∈ ys, ∀ (g : Address × Nat), g ∈ e.fetches →
        Span (Requirements.ByteEqual.RISCV64.codeExtent u) g.1 g.2 ∧
          ∀ i < g.2, (view p u).executable (g.1 + BitVec.ofNat 64 i)) :
      ChildSafety c (.endpoint j) s (.endpoint xs ys) t
  | message {s u t j xs ys}
      (en : RequestMessage.RISCV64.Entry p u (childPC base .message))
      (run : RequestMessage.RISCV64.Completed (childPC base .message) u t ys)
      (grants : ∀ e ∈ ys, RequestMessage.RISCV64.Granted p u (childPC base .message) e) :
      ChildSafety c (.message j) s (.message xs ys) t
  | send {s u t j xs ys}
      (en : SendMessage.RISCV64.Interface (c j) u)
      (run : SendMessage.RISCV64.Execution (c j) u ys t)
      (safe : SendMessage.RISCV64.Protected (c j) u ys)
      (race : SendMessage.RISCV64.RaceFree (c j) u t ys)
      (delivery : SendMessage.Accounted (selectSlot l j) ((issue l (ramView p initial) a i j).input) (ramView p s) (ramView p t))
      (recorded : SendMessage.RISCV64.Recorded (c j) u
        (SendMessage.RISCV64.labels (c j).base (selectSlot l j) u ((issue l (ramView p initial) a i j).input)) ys) :
      ChildSafety c (.send j) s (.send xs ys) t
  | nonce {s u t j xs ys}
      (en : Copy.RISCV64.Entry (MsgFinish.RISCV64.layout p) (childPC base .copy) u)
      (run : Copy.RISCV64.Call (childPC base .copy) u t ys)
      (fetch : ∀ e ∈ ys, ∀ g ∈ e.granules, Span (Copy.RISCV64.codeRegion (childPC base .copy)) g.1 g.2 ∧
        ∀ i < g.2, (MsgFinish.RISCV64.layout p).executable (g.1 + BitVec.ofNat 64 i))
      (reads : ∀ q ∈ ys.filterMap Copy.RISCV64.Access.read,
        (Copy.RISCV64.input u).Contains q ∧ (MsgFinish.RISCV64.layout p).readable q)
      (writes : ∀ q ∈ ys.filterMap Copy.RISCV64.Access.write,
        (Copy.RISCV64.output u).Contains q ∧ (MsgFinish.RISCV64.layout p).writable q) :
      ChildSafety c (.nonce j) s (.nonce xs ys) t

theorem children {op event} (one : Audit c op s event t) :
    ChildSafety c op s event t := by
  cases one with
  | body => exact .body
  | node _ _ en run _ =>
    have ok := (RISCV64.discv5_equal.equal.memorySafety _ _ en).2 _ _ run
    exact .node en run ok.2.1 ok.2.2
  | endpoint _ _ en run _ =>
    have ok := (RISCV64.discv5_equal.equal.memorySafety _ _ en).2 _ _ run
    exact .endpoint en run ok.2.1 ok.2.2
  | message _ _ _ en run _ =>
    have ok := RISCV64.discv5_request_message.equal.memorySafety _ _ _ _ _ en run
    exact .message en run ok.1
  | send _ _ en run _ _ out safe race =>
    exact .send en run safe race out.commit (SendMessage.RISCV64.correct en.call run).1
  | nonce _ _ _ en run _ =>
    have ok := RISCV64.discv5_copy.equal.memorySafety _ _ _ _ _ en run
    exact .nonce en run ok.1 ok.2.1 ok.2.2.1


end Discv5.RequestsResend.RISCV64
