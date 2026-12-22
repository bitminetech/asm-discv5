import ImportedProofs.Secp256k1Sign.InitPublic
import ImportedProofs.Secp256k1PublicKey.ARM64.Equal

namespace Discv5.Init.ARM64.KeyCall

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Discv5.Imported
open Secp256k1PublicKey
open Secp256k1PublicKey.ARM64
open Secp256k1PointMul.ARM64 (view view_reg view_mem restricted_read8 restore_linked_path)
open EthLibIdentity.Cryptography.Secp256k1 (ofBytesBE)
open AES128GHASH.RV64 (octets)

set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

noncomputable def child (p : Addr) (s : State) := view (cpuCallScope p s) s

structure Entry (p : Addr) (s : State) (c : Config) : Prop where
  pc : s.pc = p
  bytes : octets s.mem (s.readReg64 .x0) 32 = c.key.toList
  ready : CallerResources p (cpuCallScope p s) ⟨child p s,0⟩

structure Together (s t : State) : Prop where
  stack : s.sp = t.sp
  args : ∀ r ∈ ([0,1] : List (BitVec 5)), s.readReg64 (.gpr r) = t.readReg64 (.gpr r)
  link : s.readReg64 .lr = t.readReg64 .lr

variable {p : Addr} {s t : State} {a b : Config}

theorem Entry.scalar (h : Entry p s a) : scalarOf (child p s) = ofBytesBE a.key.toList := by
  rw [scalarOf,decode_private_at,decodePrivate,private_bytes_eq,child,view_reg]
  have bytes := h.bytes
  simp only [view_mem,octets,restricted_read8] at bytes ⊢
  exact congrArg (fun xs => ofBytesBE xs) bytes

theorem Entry.same (h : Entry p s a) (k : Entry p t b) (pub : a.scalar.isSome = b.scalar.isSome)
    (cpu : Together s t) : DispatchPublic (child p s) (child p t) := by
  refine ⟨⟨h.pc.trans k.pc.symm,cpu.stack,?_⟩,?_⟩
  · intro r mem
    simp only [child,view_reg,cpu.args r mem]
  · change validScalar (scalarOf (child p s)) ↔ validScalar (scalarOf (child p t))
    rw [h.scalar,k.scalar,← not_iff_not,← scalar_none,← scalar_none]
    have valid := pub
    cases l : a.scalar <;> cases r : b.scalar <;> simp [l,r] at valid ⊢

def budget := Secp256k1PointMul.ARM64.instructionCount + 116752

inductive Retired (s t : State) : Prop
  | accepted (done : ReturnedSuccess s t (scalarOf s))
  | rejected (invalid : ¬validScalar (scalarOf s)) (done : Rejected s t)

theorem serial_pair (h : Entry p s a) (k : Entry p t b) (pub : a.scalar.isSome = b.scalar.isSome)
    (cpu : Together s t) :
    ∃ tr u v, LinkedExecution (images p) (child p s) tr u ∧
      LinkedExecution (images p) (child p t) tr v ∧ tr.length ≤ budget ∧
      Retired (child p s) u ∧ Retired (child p t) v := by
  have same := h.same k pub cpu
  have links : (child p s).readReg64 .lr = (child p t).readReg64 .lr := by
    simp only [child,view_reg,cpu.link]
  have left := h.ready.rejection
  have right := k.ready.rejection
  have rs := left.entry.dispatch left.image
  have rt := right.entry.dispatch right.image
  by_cases valid : validScalar (scalarOf (child p s))
  · obtain ⟨tr,u,run,x,⟨l⟩,bound⟩ := successful_serial_traced (child p s) rs h.pc
      left.running left.image valid
      (h.ready.prepared.successStages left.entry h.ready.affine h.ready.output valid)
    have good := same.branch.mp valid
    obtain ⟨other,v,ran,y,⟨r⟩,_⟩ := successful_serial_traced (child p t) rt k.pc
      right.running right.image good
      (k.ready.prepared.successStages right.entry k.ready.affine k.ready.output good)
    have eq := l.public r same links h.pc valid rs rt left.image right.image left.running right.running
    rw [← eq] at ran
    exact ⟨tr,u,v,run,ran,bound,.accepted x,.accepted y⟩
  · obtain ⟨tr,u,v,run,ran,bound,x,y⟩ := rejection_public same links h.pc rs rt
      left.image right.image left.running right.running valid
    exact ⟨tr,u,v,run,ran,by rw [bound,budget]; omega,
      .rejected valid x,.rejected (fun good => valid (same.branch.mpr good)) y⟩

end Discv5.Init.ARM64.KeyCall
