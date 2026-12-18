import ImportedProofs.Discv5HandleMessage.RISCV64Policies
import ImportedProofs.Discv5HandleMessage.RISCV64Visibility
import ImportedProofs.Discv5HandleMessage.RISCV64Complete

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
open Rlp.Reference (Record itemAt)
variable {c : Driver p base l code d b initial} {outcome : Decision} {fields : List Item} {rs : Array Record}


variable {other s' t' : Machine} {d' : SendMessage.Input} {b' : Directory}
  {c' : Driver p base l code d' b' other}

open RequestDispatch (Prefix)

def MatchPolicy {sp sp' : Word}
    (v : HandlerDriver p (childPC base (callee h)) (childLayout l sp) (ramView p initial) d b id xs code s h)
    (w : HandlerDriver p (childPC base (callee h)) (childLayout l sp') (ramView p other) d' b' id xs code s' h)
    (policy : Policy (HandlerTrace h)) : Prop :=
  ∃ e : sp' = sp,
    policy = handlerPolicy p (childPC base (callee h)) (childLayout l sp) (ramView p initial) (ramView p other) d d' b b' id xs code s s' h v
      (show HandlerDriver p (childPC base (callee h)) (childLayout l sp) (ramView p other) d' b' id xs code s' h from e ▸ w)

theorem MatchPolicy.checked {sp sp' : Word}
    {v : HandlerDriver p (childPC base (callee h)) (childLayout l sp) (ramView p initial) d b id xs code s h}
    {w : HandlerDriver p (childPC base (callee h)) (childLayout l sp') (ramView p other) d' b' id xs code s' h}
    {policy : Policy (HandlerTrace h)} (same : MatchPolicy (base := base) v w policy) :
    policy.Checked (service p (childPC base (callee h)) (childLayout l sp) (ramView p initial) d b id xs code s h v)
      (service p (childPC base (callee h)) (childLayout l sp') (ramView p other) d' b' id xs code s' h w) := by
  obtain ⟨e,eq⟩ := same
  subst sp'
  subst policy
  exact checked_policy v w

structure Comparable (c : Driver p base l code d b initial) (c' : Driver p base l code d' b' other)
    (plaintext : ByteArray) (offset : Nat) : Prop where
  ptr : stackPointer initial = stackPointer other
  placement : c.pl = c'.pl
  authority : c.access = c'.access
  child : ∀ id xs h s s',
    Prefix (Step c) (parts base initial l offset (messageBody plaintext) (reference plaintext.data.toList)) initial (.handle id xs h) s →
    Prefix (Step c') (parts base other l offset (messageBody plaintext) (reference plaintext.data.toList)) other (.handle id xs h) s' →
    ∃ policy, MatchPolicy (base := base) (c.select id xs h s) (c'.select id xs h s') policy ∧ policy.common

theorem same_parts (same : Comparable c c' plaintext offset) (decision : Decision) :
    parts base initial l offset body decision = parts base other l offset body decision := by
  obtain ⟨enter,exit⟩ := edge_trace base same.ptr
  cases decision <;> simp only [parts,headParts,shortTrace,enter,exit]

end Discv5.HandleMessage.RISCV64
