import ImportedProofs.Discv5HandleMessage.X86_64Policies
import ImportedProofs.Discv5HandleMessage.X86_64Visibility
import ImportedProofs.Discv5HandleMessage.X86_64Complete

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
open Rlp.Reference (Record itemAt)
variable {c : Driver auth l code d b initial} {outcome : Decision} {fields : List Item} {rs : Array Record}


variable {other s' t' : Cpu} {d' : SendMessage.Input} {b' : Directory}
  {c' : Driver auth l code d' b' other}

open RequestDispatch (Prefix)

def MatchPolicy {sp sp' : Word}
    (v : HandlerDriver (childLayout l sp) (byteView initial.mem) d b id xs code s h)
    (w : HandlerDriver (childLayout l sp') (byteView other.mem) d' b' id xs code s' h)
    (policy : Policy (HandlerTrace h)) : Prop :=
  ∃ e : sp' = sp,
    policy = handlerPolicy auth (childLayout l sp) (byteView initial.mem) (byteView other.mem) d d' b b' id xs code s s' h v
      (show HandlerDriver (childLayout l sp) (byteView other.mem) d' b' id xs code s' h from e ▸ w)

theorem MatchPolicy.checked {sp sp' : Word}
    {v : HandlerDriver (childLayout l sp) (byteView initial.mem) d b id xs code s h}
    {w : HandlerDriver (childLayout l sp') (byteView other.mem) d' b' id xs code s' h}
    {policy : Policy (HandlerTrace h)} (same : MatchPolicy (auth := auth) v w policy) :
    policy.Checked (service auth (childLayout l sp) (byteView initial.mem) d b id xs code s h v)
      (service auth (childLayout l sp') (byteView other.mem) d' b' id xs code s' h w) := by
  obtain ⟨e,eq⟩ := same
  subst sp'
  subst policy
  exact checked_policy v w

structure Comparable (c : Driver auth l code d b initial) (c' : Driver auth l code d' b' other)
    (plaintext : ByteArray) (offset : Nat) : Prop where
  start : initial.rip = other.rip
  ptr : initial.regs.rsp = other.regs.rsp
  placement : c.pl = c'.pl
  authority : c.access = c'.access
  child : ∀ id xs h s s',
    Prefix (Step c) (parts initial l offset (messageBody plaintext) (reference plaintext.data.toList)) initial (.handle id xs h) s →
    Prefix (Step c') (parts other l offset (messageBody plaintext) (reference plaintext.data.toList)) other (.handle id xs h) s' →
    ∃ policy, MatchPolicy (auth := auth) (c.select id xs h s) (c'.select id xs h s') policy ∧ policy.common

theorem same_parts (same : Comparable c c' plaintext offset) (decision : Decision) :
    parts initial l offset body decision = parts other l offset body decision := by
  obtain ⟨enter,exit⟩ := edge_trace same.start same.ptr
  have route (target : Option Handler) : toHandler initial target = toHandler other target := by
    cases target <;> simp only [toHandler,stack,same.ptr,same.start]
  have go (id : ByteArray) (xs : List Item) (target : Option Handler) :
      dispatchParts initial id xs target = dispatchParts other id xs target := by
    cases target <;> simp only [dispatchParts,route,same.start]
  cases decision <;> simp only [parts,headParts,fieldParts,idParts,shortTrace,enter,exit,
    toBody,toDecoder,afterRoot,afterField,toIdentifier,go,stack,same.ptr,same.start]

end Discv5.HandleMessage.X86_64
