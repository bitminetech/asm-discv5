import ImportedProofs.Secp256k1Sign.InitSupplierKey
import ImportedProofs.Secp256k1Sign.InitKeyPairARM64
import ImportedProofs.Secp256k1PointMul.ARM64.ChildView

namespace Discv5.Init.ARM64.KeyCall

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.Secp256k1.PublicKey
open Crypto.Secp256k1.PublicKey.ARM64
open Discv5.Imported.Secp256k1PointMul.ARM64 (view view_reg view_mem restricted_read8)
open EthLibIdentity.Cryptography.Secp256k1 (ofBytesBE)
open AES128GHASH.RV64 (octets)

set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

noncomputable def child (p : BitVec 64) (s : State) := view (borrowScope p s) s

structure Ready (p : BitVec 64) (s : State) : Prop where
  initial : Crypto.Secp256k1.PublicKey.ARM64.Entry p (child p s)
  tables : TableValues p (child p s)
  placed : Placement p (child p s)
  returnSite : ∀ r, (imagesAt p r).fetch (s.readReg64 .lr) = none

structure Entry (p : BitVec 64) (s : State) (c : Config) : Prop where
  pc : s.pc = p
  bytes : octets s.mem (s.readReg64 .x0) 32 = c.key.toList
  ready : Ready p s

structure Together (s t : State) : Prop where
  stack : s.sp = t.sp
  args : ∀ r ∈ ([0,1] : List (BitVec 5)), s.readReg64 (.gpr r) = t.readReg64 (.gpr r)
  link : s.readReg64 .lr = t.readReg64 .lr

variable {p : BitVec 64} {s t : State} {a b : Config}

theorem Entry.scalar (h : Entry p s a) : inputValue (child p s) = ofBytesBE a.key.toList := by
  apply SupplierKey.key_value
  simpa only [child,view_reg,view_mem,octets,restricted_read8] using h.bytes

theorem Entry.same (h : Entry p s a) (k : Entry p t b) (pub : a.scalar.isSome = b.scalar.isSome)
    (cpu : Together s t) : SamePublic (child p s) (child p t) := by
  refine ⟨h.ready.initial.pc.trans k.ready.initial.pc.symm, cpu.stack, ?_, ?_, cpu.link, ?_⟩
  · exact cpu.args 0 (by decide)
  · exact cpu.args 1 (by decide)
  · rw [h.scalar,k.scalar,SupplierKey.valid_key,SupplierKey.valid_key,pub]

def budget := 4581503

inductive Retired (s t : State) : Prop
  | accepted {bytes} (done : Accepted s t bytes) (ref : derive (inputValue s) = some bytes)
  | rejected (invalid : valid (inputValue s) = false) (done : Rejected s t)

theorem serial_pair (h : Entry p s a) (k : Entry p t b) (pub : a.scalar.isSome = b.scalar.isSome)
    (cpu : Together s t) :
    ∃ tr u v, LinkedExecution (imagesAt p) (child p s) tr u ∧
      LinkedExecution (imagesAt p) (child p t) tr v ∧ tr.length ≤ budget ∧
      Retired (child p s) u ∧ Retired (child p t) v := by
  have same := h.same k pub cpu
  cases ok : valid (inputValue (child p s)) with
  | false =>
    have bad := same.acceptance.symm.trans ok
    obtain ⟨tr,x,y,bound⟩ := Supplier.reject_bounded h.ready.initial k.ready.initial same ok
    exact ⟨tr,_,_,x,y,bound,.rejected ok (rejected_replay h.ready.initial ok).2,
      .rejected bad (rejected_replay k.ready.initial bad).2⟩
  | true =>
    obtain ⟨u,v,tr,x,y,⟨_,l,i⟩,⟨_,r,j⟩,bound⟩ := Supplier.accept_bounded h.ready.initial
      k.ready.initial h.ready.tables k.ready.tables h.ready.placed k.ready.placed same ok
    exact ⟨tr,u,v,x,y,bound,.accepted l i,.accepted r j⟩

end Discv5.Init.ARM64.KeyCall
