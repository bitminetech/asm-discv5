import ImportedProofs.Discv5RequestsResend.ARM64Cost
namespace Discv5.RequestsResend.ARM64
open RequestDispatch
open Reply (upper)
open RequestDispatch.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {a : Fin 32} {code : Address → Prop}
variable {initial s t : State}
variable {j : Fin 32}

variable {c : Driver l i a code initial}

inductive ChildSafety (c : Driver l i a code initial) :
    RequestsResend.Op → State → Event → State → Prop where
  | body {s t part xs} : ChildSafety c (.body part) s (.body xs) t
  | node {s u t j xs ys}
      (en : Requirements.ByteEqual.ARM64.Entry u)
      (run : Requirements.ByteEqual.ARM64.Completed u t ys)
      (reads : ∀ q ∈ ys.filterMap Prod.snd,
        Requirements.ByteEqual.ARM64.authorized u q ∧ u.mem.canRead q 1 = true)
      (fetch : ∀ e ∈ ys, u.mem.canExec e.1 4 = true ∧
        ∀ i < 4, (Requirements.ByteEqual.ARM64.codeExtent u).Contains (e.1 + BitVec.ofNat 64 i)) :
      ChildSafety c (.node j) s (.node xs ys) t
  | endpoint {s u t j xs ys}
      (en : Requirements.ByteEqual.ARM64.Entry u)
      (run : Requirements.ByteEqual.ARM64.Completed u t ys)
      (reads : ∀ q ∈ ys.filterMap Prod.snd,
        Requirements.ByteEqual.ARM64.authorized u q ∧ u.mem.canRead q 1 = true)
      (fetch : ∀ e ∈ ys, u.mem.canExec e.1 4 = true ∧
        ∀ i < 4, (Requirements.ByteEqual.ARM64.codeExtent u).Contains (e.1 + BitVec.ofNat 64 i)) :
      ChildSafety c (.endpoint j) s (.endpoint xs ys) t
  | message {s u t j xs ys}
      (en : RequestMessage.ARM64.Entry u)
      (run : RequestMessage.ARM64.completed u t ys)
      (grants : ∀ e ∈ ys, RequestMessage.ARM64.Granted u e) :
      ChildSafety c (.message j) s (.message xs ys) t
  | send {s u t j xs ys}
      (en : SendMessage.ARM64.Interface (c j) u)
      (run : SendMessage.ARM64.Execution (c j) u ys t)
      (safe : SendMessage.ARM64.Protected (c j) u ys)
      (race : SendMessage.ARM64.RaceFree (c j) u t ys)
      (delivery : SendMessage.Accounted (selectSlot l j) ((issue l initial.mem a i j).input) s.mem t.mem)
      (recorded : SendMessage.ARM64.Recorded (c j) u
        (SendMessage.ARM64.labels u.pc (selectSlot l j) u ((issue l initial.mem a i j).input)) ys) :
      ChildSafety c (.send j) s (.send xs ys) t
  | nonce {s u t j xs ys}
      (en : Copy.ARM64.Entry u)
      (run : Copy.ARM64.Completed u t ys)
      (grants : ∀ e ∈ ys, Copy.ARM64.Granted u e) :
      ChildSafety c (.nonce j) s (.nonce xs ys) t

theorem children {op event} (one : Audit c op s event t) :
    ChildSafety c op s event t := by
  cases one with
  | body => exact .body
  | node _ _ en run _ =>
    have ok := (ARM64.discv5_equal.equal.memorySafety _ en).2 _ _ run
    exact .node en run ok.2.1 ok.2.2
  | endpoint _ _ en run _ =>
    have ok := (ARM64.discv5_equal.equal.memorySafety _ en).2 _ _ run
    exact .endpoint en run ok.2.1 ok.2.2
  | message _ _ _ en run _ =>
    have ok := ARM64.discv5_request_message.equal.memorySafety _ _ _ en run
    exact .message en run ok.1
  | send _ _ en run _ _ out safe race =>
    exact .send en run safe race out.commit (SendMessage.ARM64.correct en.call run).1
  | nonce _ _ _ en run _ =>
    have ok := ARM64.discv5_copy.equal.memorySafety _ _ _ en run
    exact .nonce en run ok.1


end Discv5.RequestsResend.ARM64
