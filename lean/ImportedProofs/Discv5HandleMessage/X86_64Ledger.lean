import ImportedProofs.Discv5HandleMessage.X86_64Stream

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 1500000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : Cpu}



open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}

open PacketEncode.X86_64 (fixedRegs)
variable {auth : MsgFinish.X86_64.Authority}
variable {code : Word → Prop} {t : Cpu}

open EthLib.Serialization.Rlp (Item)
open RequestDispatch (Chain)
variable {b : Directory} {h : Handler} {id : ByteArray} {xs : List Item} {u : Cpu}

open Rlp.Baseline (SafeTrace)
open OnPong.X86_64 (Returned)
variable {c : Driver auth l code d b initial}

def ParseAudit (c : Driver auth l code d b initial) (body : ByteArray)
    (s : Cpu) (ys : List Rlp.Baseline.Event) (t : Cpu) :=
  ∃ size : RLPDecode.Site.admits .message body,
    Rlp.Baseline.Entry RLPDecode.X86.target .decode (decoder l body size).call c.pl c.access s ∧
    RLPDecode.X86.target.run c.pl c.access (fun _ bytes => bytes)
        (2048 * (1 + body.size)) s = some (t,ys) ∧
      Returned s t ∧ ys.length ≤ 2048 * (1 + body.size) ∧
      SafeTrace (decoder l body size).call c.pl c.access [] ys ∧
      RLPDecode.X86.target.callsAndEffects .decode s ys ∧
      RLPDecode.X86.target.timing s ys ∧
      RLPDecode.X86.target.disclosures (decoder l body size).call s t ys

inductive Audit (c : Driver auth l code d b initial) :
    Part Access → Cpu → Event → Cpu → Prop where
  | native {s t ops} (path : Replay initial.rip (continuation initial) s ops t) :
      Audit c (.native ops) s (.native ops) t
  | copy {s t ys dst src n payload}
      (issued : Issued initial payload dst src n s)
      (ranges : Ranges l dst src n) (limit : n ≤ 1279)
      (progress : Transferred (copyGrants auth) l code dst src n s t ys) :
      Audit c (.copy payload dst src n) s (.copy ys) t
  | decoder {s t ys body} (progress : ParseAudit c body s ys t) :
      Audit c (.decode body) s (.decoder ys) t
  | field {s t ys} (fields : List Item)
      (query : Queried initial l fields s)
      (entry : Discv5.Requirements.MsgField.X86_64.Entry (OnPong.X86_64.fieldAuthority auth) s (OnPong.shape (table fields)))
      (child : Discv5.Requirements.MsgField.X86_64.Completed s t ys)
      (limit : ys.length ≤ Discv5.Requirements.MsgField.X86_64.bound) (ret : Returned s t) :
      Audit c (.field fields) s (.field ys) t
  | handler {id xs h s t ys}
      (entry : (selectedService c id xs h s).entry)
      (path : (selectedService c id xs h s).run ys t)
      (budget : (selectedService c id xs h s).bound)
      (result : (selectedService c id xs h s).result ys t)
      (safe : (selectedService c id xs h s).safe ys t)
      (race : (selectedService c id xs h s).isolated ys t)
      (effects : (selectedService c id xs h s).effects ys t)
      (abi : OnPing.X86_64.Returned s t) :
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

end Discv5.HandleMessage.X86_64
