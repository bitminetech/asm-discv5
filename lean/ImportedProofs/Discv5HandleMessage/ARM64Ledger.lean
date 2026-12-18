import ImportedProofs.Discv5HandleMessage.ARM64Stream

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 1500000

open SendMessage (Layout Word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : State}


open Discv5.Bucket.ARM64 (stack)
open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}

open PacketEncode.ARM64 (fixedRegs)
open Discv5.Bucket.ARM64 (pushed)
variable {code : Word → Prop} {t : State}

open EthLib.Serialization.Rlp (Item)
open RequestDispatch (Chain)
variable {b : Directory} {h : Handler} {id : ByteArray} {xs : List Item} {u : State}

open Rlp.Baseline (SafeTrace)
open OnPong.ARM64 (Returned)
variable {c : Driver l code d b initial}

def ParseAudit (c : Driver l code d b initial) (body : ByteArray)
    (s : State) (ys : List Rlp.Baseline.Event) (t : State) :=
  ∃ size : RLPDecode.Site.admits .message body,
    Rlp.Baseline.Entry Rlp.ARM64.target .decode (decoder l body size).call c.pl c.access s ∧
    Rlp.ARM64.target.run c.pl c.access (fun _ bytes => bytes)
        (2048 * (1 + body.size)) s = some (t,ys) ∧
      Returned s t ∧ ys.length ≤ 2048 * (1 + body.size) ∧
      SafeTrace (decoder l body size).call c.pl c.access [] ys ∧
      Rlp.ARM64.target.callsAndEffects .decode s ys ∧
      Rlp.ARM64.target.timing s ys ∧
      Rlp.ARM64.target.disclosures (decoder l body size).call s t ys

inductive Audit (c : Driver l code d b initial) :
    Part Access → State → Event → State → Prop where
  | native {s t ops} (path : Replay initial.pc (continuation initial) s ops t) :
      Audit c (.native ops) s (.native ops) t
  | copy {s t ys dst src n payload}
      (issued : Issued initial payload dst src n s)
      (ranges : Ranges l dst src n) (limit : n ≤ 1279)
      (progress : Transferred l code dst src n s t ys) :
      Audit c (.copy payload dst src n) s (.copy ys) t
  | decoder {s t ys body} (progress : ParseAudit c body s ys t) :
      Audit c (.decode body) s (.decoder ys) t
  | field {s t ys} (fields : List Item)
      (query : Queried initial l fields s)
      (entry : Discv5.Requirements.MsgField.ARM64.Entry s (OnPong.shape (table fields)))
      (child : Discv5.Requirements.MsgField.ARM64.Completed s t ys)
      (limit : ys.length ≤ Discv5.Requirements.MsgField.ARM64.bound) (ret : Returned s t) :
      Audit c (.field fields) s (.field ys) t
  | handler {id xs h s t ys}
      (entry : (selectedService c id xs h s).entry)
      (path : (selectedService c id xs h s).run ys t)
      (budget : (selectedService c id xs h s).bound)
      (result : (selectedService c id xs h s).result ys t)
      (safe : (selectedService c id xs h s).safe ys t)
      (race : (selectedService c id xs h s).isolated ys t)
      (effects : (selectedService c id xs h s).effects ys t)
      (abi : OnPing.ARM64.Returned s t) :
      Audit c (.handle id xs h) s (.handler h ys) t

theorem audited_local {ops es} (path : Chain (Audit c) ops s es t) :
    es.flatMap Event.localOps = ops.flatMap Part.localOps := by
  induction path with
  | nil => rfl
  | cons first _ ih =>
    rw [List.flatMap_cons,List.flatMap_cons,ih]
    cases first <;> rfl

theorem audited_wrapper {es} (path : Chain (Audit c)
    (parts initial l offset (messageBody plaintext) (reference plaintext.data.toList)) initial es t) :
    es.flatMap Event.localOps = wrapper initial l offset (reference plaintext.data.toList) :=
  (audited_local path).trans (parts_local _)

end Discv5.HandleMessage.ARM64
