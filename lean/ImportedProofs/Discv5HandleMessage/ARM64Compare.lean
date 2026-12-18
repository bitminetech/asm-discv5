import ImportedProofs.Discv5HandleMessage.ARM64Policies
import ImportedProofs.Discv5HandleMessage.ARM64Visibility
import ImportedProofs.Discv5HandleMessage.ARM64Complete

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
open Rlp.Reference (Record itemAt)
variable {c : Driver l code d b initial} {outcome : Decision} {fields : List Item} {rs : Array Record}


variable {other s' t' : State} {d' : SendMessage.Input} {b' : Directory}
  {c' : Driver l code d' b' other}

open RequestDispatch (Prefix)

def MatchPolicy {sp sp' : Word}
    (v : HandlerDriver (childLayout l sp) initial.mem d b id xs code s h)
    (w : HandlerDriver (childLayout l sp') other.mem d' b' id xs code s' h)
    (policy : Policy (HandlerTrace h)) : Prop :=
  ∃ e : sp' = sp,
    policy = handlerPolicy (childLayout l sp) initial.mem other.mem d d' b b' id xs code s s' h v
      (show HandlerDriver (childLayout l sp) other.mem d' b' id xs code s' h from e ▸ w)

theorem MatchPolicy.checked {sp sp' : Word}
    {v : HandlerDriver (childLayout l sp) initial.mem d b id xs code s h}
    {w : HandlerDriver (childLayout l sp') other.mem d' b' id xs code s' h}
    {policy : Policy (HandlerTrace h)} (same : MatchPolicy v w policy) :
    policy.Checked (service (childLayout l sp) initial.mem d b id xs code s h v)
      (service (childLayout l sp') other.mem d' b' id xs code s' h w) := by
  obtain ⟨e,eq⟩ := same
  subst sp'
  subst policy
  exact checked_policy v w

structure Comparable (c : Driver l code d b initial) (c' : Driver l code d' b' other)
    (plaintext : ByteArray) (offset : Nat) : Prop where
  start : initial.pc = other.pc
  ptr : initial.sp = other.sp
  placement : c.pl = c'.pl
  authority : c.access = c'.access
  child : ∀ id xs h s s',
    Prefix (Step c) (parts initial l offset (messageBody plaintext) (reference plaintext.data.toList)) initial (.handle id xs h) s →
    Prefix (Step c') (parts other l offset (messageBody plaintext) (reference plaintext.data.toList)) other (.handle id xs h) s' →
    ∃ policy, MatchPolicy (c.select id xs h s) (c'.select id xs h s') policy ∧ policy.common

theorem same_parts (same : Comparable c c' plaintext offset) (decision : Decision) :
    parts initial l offset body decision = parts other l offset body decision := by
  obtain ⟨enter,exit⟩ := edge_trace same.start same.ptr
  have route (target : Option Handler) : toHandler initial target = toHandler other target := by
    cases target <;> simp only [toHandler,same.start]
  have go (id : ByteArray) (xs : List Item) (target : Option Handler) :
      dispatchParts initial id xs target = dispatchParts other id xs target := by
    cases target <;> simp only [dispatchParts,route,same.start]
  cases decision <;> simp only [parts,headParts,fieldParts,idParts,shortTrace,enter,exit,
    toBody,toDecoder,afterRoot,afterField,toIdentifier,go,same.start]

end Discv5.HandleMessage.ARM64
