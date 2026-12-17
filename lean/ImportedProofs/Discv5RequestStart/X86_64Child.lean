import ImportedProofs.Discv5RequestStart.X86_64Cost
namespace Discv5.RequestStart.X86_64
open RequestDispatch
open Reply (upper)
open RequestDispatch.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {a : Args} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {j : Fin 32}

variable {c : Driver l i a code initial}

inductive ChildSafety (auth : MsgFinish.X86_64.Authority) (c : Driver l i a code initial) :
    RequestStart.Op → Cpu → Event → Cpu → Prop where
  | body {s t part xs} : ChildSafety auth c (.body part) s (.body xs) t
  | clear {s u t j xs ys}
      (en : Zero.X86_64.Entry (zeroAuthority auth) u)
      (run : Zero.X86_64.Completed u t ys)
      (grants : ∀ e ∈ ys, Zero.X86_64.Granted (zeroAuthority auth) u e) :
      ChildSafety auth c (.clear j) s (.clear xs ys) t
  | node {s u t j xs ys}
      (en : Copy.X86_64.Entry (copyAuthority auth) u)
      (run : Copy.X86_64.Completed u t ys)
      (grants : ∀ e ∈ ys, Copy.X86_64.Granted (copyAuthority auth) u e) :
      ChildSafety auth c (.node j) s (.node xs ys) t
  | message {s u t j xs ys}
      (en : RequestMessage.X86_64.Entry auth u)
      (run : RequestMessage.X86_64.completed u t ys)
      (grants : ∀ e ∈ ys, RequestMessage.X86_64.Granted auth u e) :
      ChildSafety auth c (.message j) s (.message xs ys) t
  | send {s u t j xs ys}
      (en : SendMessage.X86_64.Interface (c j) u)
      (run : SendMessage.X86_64.Execution (c j) u ys t)
      (safe : SendMessage.X86_64.Protected (c j) u ys)
      (race : SendMessage.X86_64.RaceFree (c j) u t ys)
      (delivery : SendMessage.Accounted (selectSlot l j) (packet l a i (byteView initial.mem)) (byteView s.mem) (byteView t.mem))
      (recorded : SendMessage.X86_64.Recorded (c j) u
        (SendMessage.X86_64.labels u.rip (selectSlot l j) u (packet l a i (byteView initial.mem))) ys) :
      ChildSafety auth c (.send j) s (.send xs ys) t
  | nonce {s u t j xs ys}
      (en : Copy.X86_64.Entry (copyAuthority auth) u)
      (run : Copy.X86_64.Completed u t ys)
      (grants : ∀ e ∈ ys, Copy.X86_64.Granted (copyAuthority auth) u e) :
      ChildSafety auth c (.nonce j) s (.nonce xs ys) t

theorem children {op event} (one : Audit auth c op s event t) :
    ChildSafety auth c op s event t := by
  cases one with
  | body => exact .body
  | clear _ _ en run _ =>
    have ok := X86_64.discv5_zero.equal.memorySafety _ _ _ _ en run
    exact .clear en run ok.1
  | node _ _ en run _ =>
    have ok := X86_64.discv5_copy.equal.memorySafety _ _ _ _ en run
    exact .node en run ok.1
  | message _ _ _ en run _ =>
    have ok := X86_64.discv5_request_message.equal.memorySafety _ _ _ _ en run
    exact .message en run ok.1
  | send _ _ en run _ _ out safe race =>
    exact .send en run safe race out.commit (SendMessage.X86_64.correct en.call run).1
  | nonce _ _ _ en run _ =>
    have ok := X86_64.discv5_copy.equal.memorySafety _ _ _ _ en run
    exact .nonce en run ok.1


end Discv5.RequestStart.X86_64
