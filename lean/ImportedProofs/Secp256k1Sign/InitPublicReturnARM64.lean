import ImportedProofs.Secp256k1Sign.InitPublicKeyARM64

namespace Discv5.Init.ARM64.KeyCall

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.Baseline (CallAccess)
open Discv5.Imported
open Secp256k1PublicKey
open Secp256k1PublicKey.ARM64
open Secp256k1PointMul.ARM64 (view view_reg view_mem restricted_read8 restore_linked_path)
open EthLibIdentity.Cryptography.Secp256k1 (ofBytesBE)

set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

variable {p : Addr} {s t : State} {a b : Config}

structure Return (p : Addr) (s t : State) (a : Config) (tr : List InstructionObservation) : Prop where
  run : LinkedExecution (images p) s tr t
  stack : t.sp = s.sp
  pc : t.pc = s.readReg64 .lr
  live : t.status = .Running
  saved : ∀ i : Fin 12, t.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)
  platform : ScalarRegisters s t
  frame : ∀ q, ¬(cpuCallScope p s).exclusive q → t.mem.cells q = s.mem.cells q
  first : ∀ e ∈ tr, e.pc ≠ s.readReg64 .lr
  access : ∀ e ∈ tr, CallAccess (cpuCallScope p s) (observedAccessEvent e)
  result : match a.keyResult with
    | none => t.readReg64 .x0 = 4
    | some key => t.readReg64 .x0 = 0 ∧ compressedAt t.mem (s.readReg64 .x1) = key.data.toList

theorem restore {tr u} (h : Entry p s a) (run : LinkedExecution (images p) (child p s) tr u)
    (done : Retired (child p s) u) : ∃ t, Return p s t a tr := by
  obtain ⟨t,ran,eq,frame⟩ := restore_linked_path (scope := cpuCallScope p s) run s rfl
  have access := run.borrowed_accesses h.ready.rejection.permissions
  have first := before_return run h.ready.rejection.textValid h.ready.rejection.textOutside
  have back : ∀ e ∈ tr, e.pc ≠ s.readReg64 .lr := by
    change ∀ e ∈ tr, e.pc ≠ (child p s).readReg64 .lr at first
    simpa only [child,view_reg] using first
  have platform := linked_scalar_registers ran
  have scalar := h.scalar
  subst u
  cases done with
  | rejected bad x =>
    rw [scalar] at bad
    refine ⟨t,ran,x.stack,?_,x.live,?_,platform,frame,back,access,?_⟩
    · simpa only [child,view_reg,Secp256k1PointMul.ARM64.view_pc] using x.pc
    · simpa only [child,view_reg] using x.saved
    · rw [Config.keyResult,scalar_none.mpr bad]
      simpa only [view_reg] using x.status
  | accepted x =>
    have out := x.output
    rw [scalar] at out
    obtain ⟨d,ok,bytes⟩ := public_key (c := a) out
    refine ⟨t,ran,x.stack,?_,x.live,?_,platform,frame,back,access,?_⟩
    · simpa only [child,view_reg,Secp256k1PointMul.ARM64.view_pc] using x.pc
    · simpa only [child,view_reg] using x.saved
    · rw [Config.keyResult,ok]
      refine ⟨by simpa only [view_reg] using x.status,?_⟩
      have inputs (q : Addr) : privateBytesAt (view (cpuCallScope p s) t).mem q =
          privateBytesAt t.mem q := by
        funext j
        simp only [privateBytesAt,view_mem,restricted_read8]
      simp only [compressedAt,child,view_reg] at bytes ⊢
      rw [inputs,view_mem,restricted_read8] at bytes
      exact bytes.symm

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
