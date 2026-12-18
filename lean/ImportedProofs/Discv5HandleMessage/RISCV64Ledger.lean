import ImportedProofs.Discv5HandleMessage.RISCV64Stream

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 1500000

open SendMessage (Layout Word)
open PacketEncode.RISCV64 (ramView view_word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {p : Placement} {base stop : Address} {s : Machine}


variable {initial : Machine}
open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}

open PacketEncode.RISCV64 (fixedRegs)
open Discv5.Bucket.RISCV64 (pushState)
variable {code : Word → Prop} {t : Machine}

open EthLib.Serialization.Rlp (Item)
open RequestDispatch (Chain)
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort hiding Machine
open Discv5.Reseed.RISCV64
variable {b : Directory} {h : Handler} {id : ByteArray} {xs : List Item} {u : Machine}

open Rlp.Baseline (SafeTrace)
open OnPong.RISCV64 (Returned)
open Discv5.RLPDecode.RISCV64User (Input BatchLocalPath)
variable {c : Driver p base l code d b initial}

def ParseAudit (c : Driver p base l code d b initial) (body : ByteArray)
    (s : Machine) (ys : List instruction) (t : Machine) :=
  ∃ size : RLPDecode.Site.admits .message body,
    Input (decoder l body size) c.pl c.access (c.cpu s) ∧
    ∃ u, BatchLocalPath c.layout c.ram s (c.cpu s) c.peers ys (parseTrace c.pl l body) t u ∧
      ys.length = c.peers.length ∧ c.peers.length ≤ 2048 * (1 + body.size) ∧
      SafeTrace (decoder l body size).call c.pl c.access [] (parseTrace c.pl l body) ∧
      (∀ e ∈ parseTrace c.pl l body, e.sp = c.pl.stack.base) ∧
      VirtualState c.layout t u ∧ SystemRegistersAgree s t ∧ NativeEffects s t ∧
      RAMFrame c.ram s t ∧ ((∀ batch ∈ c.peers, batch = []) → RAMFrame c.layout.owned s t) ∧
      Returned s t ∧ t.regs.get? .x10 = some (u.reg 10#5)

inductive Audit (c : Driver p base l code d b initial) :
    Part Access → Machine → Event → Machine → Prop where
  | native {s t ops} (path : BodyReplay base (link initial) s ops t) :
      Audit c (.native ops) s (.native ops) t
  | copy {s t ys dst src n payload}
      (issued : Issued base initial payload dst src n s)
      (ranges : Ranges l dst src n) (limit : n ≤ 1279)
      (progress : Transferred p base l code dst src n s t ys) :
      Audit c (.copy payload dst src n) s (.copy ys) t
  | decoder {s t ys body} (progress : ParseAudit c body s ys t) :
      Audit c (.decode body) s (.decoder ys) t
  | field {s t ys} (fields : List Item)
      (query : Queried p base initial l fields s)
      (entry : Discv5.Requirements.MsgField.RISCV64.Entry (view p s) s (OnPong.shape (table fields)))
      (child : Discv5.Requirements.MsgField.RISCV64.Completed s t ys)
      (limit : ys.length ≤ Discv5.Requirements.MsgField.RISCV64.bound) (ret : Returned s t) :
      Audit c (.field fields) s (.field ys) t
  | handler {id xs h s t ys}
      (entry : (selectedService c id xs h s).entry)
      (path : (selectedService c id xs h s).run ys t)
      (budget : (selectedService c id xs h s).bound)
      (result : (selectedService c id xs h s).result ys t)
      (safe : (selectedService c id xs h s).safe ys t)
      (race : (selectedService c id xs h s).isolated ys t)
      (effects : (selectedService c id xs h s).effects ys t)
      (abi : OnPing.RISCV64.Returned s t) :
      Audit c (.handle id xs h) s (.handler h ys) t

theorem audited_local {ops es} (path : Chain (Audit c) ops s es t) :
    es.flatMap Event.localOps = ops.flatMap Part.localOps := by
  induction path with
  | nil => rfl
  | cons first _ ih =>
    rw [List.flatMap_cons,List.flatMap_cons,ih]
    cases first <;> rfl

theorem audited_wrapper {es} (path : Chain (Audit c)
    (parts base initial l offset (messageBody plaintext) (reference plaintext.data.toList)) initial es t) :
    es.flatMap Event.localOps = wrapper base initial l offset (reference plaintext.data.toList) :=
  (audited_local path).trans (parts_local _)

end Discv5.HandleMessage.RISCV64
