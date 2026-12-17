import ImportedProofs.Discv5RequestsResend.X86_64Cost
namespace Discv5.RequestsResend.X86_64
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

variable {l : Layout} {i : Input} {a : Fin 32} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {j : Fin 32}

variable {c : Driver l i a code initial}

inductive ChildSafety (auth : MsgFinish.X86_64.Authority) (c : Driver l i a code initial) :
    RequestsResend.Op → Cpu → Event → Cpu → Prop where
  | body {s t part xs} : ChildSafety auth c (.body part) s (.body xs) t
  | node {s u t j xs ys}
      (en : Requirements.ByteEqual.X86_64.Entry (compareAuthority auth) u)
      (run : Requirements.ByteEqual.X86_64.Completed u t ys)
      (reads : ∀ q ∈ Model.ByteEqual.X86_64.dataReads u ys,
        Requirements.ByteEqual.X86_64.ReadAllowed (compareAuthority auth) u q)
      (fetch : ∀ site ∈ ys, ∀ i < (Model.ByteEqual.X86_64.instructionAt site).len,
        (Requirements.ByteEqual.X86_64.codeExtent u).Contains (Model.ByteEqual.X86_64.sitePC u.rip site + BitVec.ofNat 64 i) ∧
        (compareAuthority auth).exec (Model.ByteEqual.X86_64.sitePC u.rip site + BitVec.ofNat 64 i) ∧
        canonical (Model.ByteEqual.X86_64.sitePC u.rip site + BitVec.ofNat 64 i) = true) :
      ChildSafety auth c (.node j) s (.node xs ys) t
  | endpoint {s u t j xs ys}
      (en : Requirements.ByteEqual.X86_64.Entry (compareAuthority auth) u)
      (run : Requirements.ByteEqual.X86_64.Completed u t ys)
      (reads : ∀ q ∈ Model.ByteEqual.X86_64.dataReads u ys,
        Requirements.ByteEqual.X86_64.ReadAllowed (compareAuthority auth) u q)
      (fetch : ∀ site ∈ ys, ∀ i < (Model.ByteEqual.X86_64.instructionAt site).len,
        (Requirements.ByteEqual.X86_64.codeExtent u).Contains (Model.ByteEqual.X86_64.sitePC u.rip site + BitVec.ofNat 64 i) ∧
        (compareAuthority auth).exec (Model.ByteEqual.X86_64.sitePC u.rip site + BitVec.ofNat 64 i) ∧
        canonical (Model.ByteEqual.X86_64.sitePC u.rip site + BitVec.ofNat 64 i) = true) :
      ChildSafety auth c (.endpoint j) s (.endpoint xs ys) t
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
      (delivery : SendMessage.Accounted (selectSlot l j) ((issue l (byteView initial.mem) a i j).input) (byteView s.mem) (byteView t.mem))
      (recorded : SendMessage.X86_64.Recorded (c j) u
        (SendMessage.X86_64.labels u.rip (selectSlot l j) u ((issue l (byteView initial.mem) a i j).input)) ys) :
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
  | node _ _ en run _ =>
    have ok := (X86_64.discv5_equal.equal.memorySafety _ _ en).2 _ _ run
    exact .node en run ok.2.1 ok.2.2
  | endpoint _ _ en run _ =>
    have ok := (X86_64.discv5_equal.equal.memorySafety _ _ en).2 _ _ run
    exact .endpoint en run ok.2.1 ok.2.2
  | message _ _ _ en run _ =>
    have ok := X86_64.discv5_request_message.equal.memorySafety _ _ _ _ en run
    exact .message en run ok.1
  | send _ _ en run _ _ out safe race =>
    exact .send en run safe race out.commit (SendMessage.X86_64.correct en.call run).1
  | nonce _ _ _ en run _ =>
    have ok := X86_64.discv5_copy.equal.memorySafety _ _ _ _ en run
    exact .nonce en run ok.1


end Discv5.RequestsResend.X86_64
