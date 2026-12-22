import Proofs.Discv5IDVerifyARM64SupplierScope

namespace Discv5.IDVerify.Supplier.ARM64

open Arm64
open Crypto.ARM64.Imported (memoryBytes32 caller_region_contains_offset BorrowEnvironment)
open Crypto.Secp256k1.Verify.ARM64 (borrowScope)
open AES128GHASH.RV64 (octets)
open Discv5.IDVerify.ARM64
open Discv5.Hash.ARM64 (stationary)

set_option maxRecDepth 32000
set_option maxHeartbeats 4200000

variable {layout : LinkLayout} {initial after : State}

theorem prepared_inputs (entry : CallerEntry layout initial) (h : Hashed initial after) :
    let child := verifyChild layout initial after
    Reads child.mem (child.readReg64 .x0) (child.readReg64 .x1) (child.readReg64 .x2) (inputs initial) := by
  let child := verifyChild layout initial after
  obtain ⟨_, regs, memory, _⟩ := prepareVerify entry h
  have key : octets child.mem (child.readReg64 .x0) 33 = (inputs initial).publicKey.toList := by
    rw [regs.key, memory]
    change octets after.mem (callerKey initial).base 33 = (readVector initial.mem (callerKey initial).base 33).toList
    rw [readVector_octets]
    apply octets_congr
    intro i hi
    exact h.outside _ (fun hp => entry.keySeparate _ ⟨hp,
      caller_region_contains_offset _ entry.keyGrant.valid i hi⟩)
  have digest : memoryBytes32 child.mem (child.readReg64 .x1) = (inputs initial).digest.map UInt8.toBitVec := by
    rw [regs.digest, memory]
    exact h.digest
  have signature : octets child.mem (child.readReg64 .x2) 64 = (inputs initial).signature.data.toList := by
    rw [regs.signature, memory, inputs_signature]
    change octets after.mem (initial.readReg64 .x2 + 96#64) 64 =
      octets initial.mem (initial.readReg64 .x2 + 96#64) 64
    apply octets_congr
    intro i hi
    apply h.outside
    intro hp
    apply entry.headerSeparate _ ⟨hp, ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset (callerHeader initial) entry.headerGrant.valid (96 + i)
      (by change 96 + i < 1064; omega)
  exact ⟨key,digest_octets digest,signature⟩

theorem project_registers {base : Addr} {s : State}
    (regs : VerifyRegisters initial s layout) : VerifyRegisters initial (project base s) layout := by
  cases s
  exact ⟨regs.pc,regs.sp,regs.link,regs.key,regs.digest,regs.signature,regs.output,regs.live⟩

structure Prepared (layout : LinkLayout) (initial after : State) (base : Addr) where
  entry : CallerEntry layout initial
  hashed : Hashed initial after
  pc : base = verifyAddress initial.pc layout
  fits : (region base).Valid
  eager : ∀ p, (borrowScope base (verifyChild layout initial after)).protected p →
    (verifyChild layout initial after).mem.isLazyFree p = false
  fpcr : BitVec 32
  ready : Invocation base (project base (verifyChild layout initial after))

variable {base : Addr}

noncomputable def Prepared.call (a : Prepared layout initial after base) : VerifyCall base :=
  projectedCall a.fpcr a.ready

theorem Prepared.data (a : Prepared layout initial after base) : Inputs a.call (inputs initial) := by
  have orig := prepared_inputs a.entry a.hashed
  exact ⟨orig.publicKey,orig.digest,orig.signature⟩

theorem Prepared.regs (a : Prepared layout initial after base) :
    VerifyRegisters initial a.call.cpu layout :=
  project_registers (prepareVerify a.entry a.hashed).2.1

theorem Prepared.loan (a : Prepared layout initial after base) :
    Loan (callScope layout initial) a.call (verifyChild layout initial after) := by
  have regs := (prepareVerify a.entry a.hashed).2.1
  obtain ⟨entry,h,rfl,ok,eager,fpcr,ready⟩ := a
  exact projected_loan entry regs ok eager fpcr ready

abbrev Environment (layout : LinkLayout) (s : State) :=
  BorrowEnvironment (callScope layout s) (fun _ => True)

/-- A paired comparison of the actual post-hash call sites. Each run has
    its own initial state, caller permissions, environment and start tick. -/
theorem Prepared.pair {other next : State}
    (a : Prepared layout initial after base) (b : Prepared layout other next base)
    (pub : PublicInput initial other)
    (left : Environment layout initial) (right : Environment layout other) (j k : Nat) :
    ∃ x y tr,
      Scheduled a.call (inputs initial) left j (verifyChild layout initial after) tr x ∧
      Scheduled b.call (inputs other) right k (verifyChild layout other next) tr y := by
  obtain ⟨u,v,tr,first,second,_,_⟩ := at_verifier a.call b.call (stationary _) (stationary _)
    a.regs b.regs a.data b.data pub
  obtain ⟨x,path⟩ := a.loan.schedule a.data left j first
  obtain ⟨y,run⟩ := b.loan.schedule b.data right k second
  exact ⟨x,y,tr,path,run⟩

end Discv5.IDVerify.Supplier.ARM64
