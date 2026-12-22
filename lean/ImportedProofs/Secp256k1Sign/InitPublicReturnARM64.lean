import ImportedProofs.Secp256k1Sign.InitPublicKeyARM64

import ImportedProofs.Secp256k1Sign.InitPacked

namespace Discv5.Init.ARM64.KeyCall

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.Baseline (CallAccess)
open Crypto.Secp256k1.PublicKey
open Crypto.Secp256k1.PublicKey.ARM64
open Discv5.Imported.Secp256k1PublicKey.ARM64 (compressedAt)
open Discv5.Imported.Secp256k1PointMul.ARM64 (view view_reg view_mem restricted_read8 restore_linked_path view_scoped)
open AES128GHASH.RV64 (octets)
open EthLibIdentity.Cryptography.Secp256k1 (ofBytesBE)

set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

variable {p : BitVec 64} {s t : State} {a b : Config}

structure Return (p : BitVec 64) (s t : State) (a : Config) (tr : List InstructionObservation) : Prop where
  run : LinkedExecution (imagesAt p) s tr t
  stack : t.sp = s.sp
  pc : t.pc = s.readReg64 .lr
  live : t.status = .Running
  saved : ∀ i : Fin 12, t.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)
  platform : Crypto.Poly1305.ARM64.NativeABIFields s t
  frame : ∀ q, ¬(borrowScope p s).exclusive q → t.mem.cells q = s.mem.cells q
  first : ∀ e ∈ tr, e.pc ≠ s.readReg64 .lr
  access : ∀ e ∈ tr, CallAccess (borrowScope p s) (observedAccessEvent e)
  result : match a.keyResult with
    | none => t.readReg64 .x0 = 4
    | some key => t.readReg64 .x0 = 0 ∧ compressedAt t.mem (s.readReg64 .x1) = key.data.toList

private theorem events_before_target {base target : BitVec 64} {s t : State}
    {events : List InstructionObservation} (run : LinkedExecution (imagesAt base) s events t)
    (outside : ∀ r, (imagesAt base r).fetch target = none) :
    ∀ event ∈ events, event.pc ≠ target := by
  induction run with
  | nil => simp
  | @step start final op routine rest allowed live checked loaded tail ih =>
    intro event member
    rcases List.mem_cons.mp member with first | later
    · subst event
      intro atTarget
      change start.pc = target at atTarget
      rw [atTarget, outside routine] at checked
      contradiction
    · exact ih event later

theorem restore {tr u} (h : Entry p s a) (run : LinkedExecution (imagesAt p) (child p s) tr u)
    (done : Retired (child p s) u) : ∃ t, Return p s t a tr := by
  obtain ⟨t,ran,eq,frame⟩ := restore_linked_path (scope := borrowScope p s) run s rfl
  have access := run.borrowed_accesses (view_scoped (borrowScope p s) s.mem)
  have first := events_before_target ran h.ready.returnSite
  have platform := platform_frame ran
  have key := SupplierKey.reference_key a
  rw [← h.scalar] at key
  subst u
  cases done with
  | rejected bad x =>
    have invalid : derive (inputValue (child p s)) = none := by simp [derive,bad]
    rw [invalid,Option.map_none] at key
    refine ⟨t,ran,x.stack,x.pc,x.live,x.saved,platform,frame,first,access,?_⟩
    rw [← key]
    exact x.status
  | accepted x ref =>
    rw [ref,Option.map_some] at key
    refine ⟨t,ran,x.stack,x.pc,x.live,x.saved,platform,frame,first,access,?_⟩
    rw [← key]
    refine ⟨x.status,?_⟩
    have bytes := SupplierKey.read_key x.output
    rw [compress_octets]
    simp only [view_mem,child,view_reg,octets,restricted_read8] at bytes
    simpa only [Vector.toList_toArray] using bytes

theorem pair_validity (h : Entry p s a) (k : Entry p t b) (pub : a.scalar.isSome = b.scalar.isSome)
    (cpu : Together s t) :
    ∃ tr u v, Return p s u a tr ∧ Return p t v b tr ∧ tr.length ≤ budget := by
  obtain ⟨tr,u,v,left,right,bound,x,y⟩ := serial_pair h k pub cpu
  obtain ⟨i,first⟩ := restore h left x
  obtain ⟨j,second⟩ := restore k right y
  exact ⟨tr,i,j,first,second,bound⟩

theorem pair (h : Entry p s a) (k : Entry p t b) (pub : Public a b)
    (cpu : Together s t) :
    ∃ tr u v, Return p s u a tr ∧ Return p t v b tr ∧ tr.length ≤ budget :=
  pair_validity h k pub.validity cpu

end Discv5.Init.ARM64.KeyCall
