import ImportedProofs.Secp256k1Sign.RecordCopiesARM64

namespace Discv5.RecordBuild.ARM64
open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.IDVerify.ARM64 (address_effect run_cons move_effect)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

set_option maxRecDepth 28000
set_option maxHeartbeats 2100000

variable {s : State} {base : Address} {n : Nat}

theorem digest_call (l : LinkLayout) (pc : s.pc = base + 0x90) :
    runDecoded (digestArgs ++ [branch l .digest]) s = child l base .digest (runDecoded digestArgs s) := by
  rw [Crypto.Poly1305.ARM64.run_append]
  apply call_effect
  change s.pc + 4 + 4 + 4 + 4 + 4 + 4 = _
  simp [pc,BitVec.add_assoc,site]

theorem digest_args (l : LinkLayout) (pc : s.pc = base + 0x90) (cursor : s.readReg64 .x0 = s.sp + 1408 + BitVec.ofNat 64 n) :
    let t := runDecoded (digestArgs ++ [branch l .digest]) s
    t.pc = target l base .digest ∧ t.readReg64 .lr = base + 0xac ∧
    t.status = s.status ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.readReg64 .x19 = s.readReg64 .x19 ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧ t.readReg64 .x0 = s.sp + 1408 ∧ t.readReg64 .x1 = BitVec.ofNat 64 n ∧
    t.readReg64 .x2 = s.sp + 1776 ∧ t.readReg64 .x3 = 1 := by
  rw [digest_call l pc]
  have sub : s.readReg64 .x0 - (s.sp + 1408) = BitVec.ofNat 64 n := by rw [cursor];bv_omega
  rw [digestArgs,run_cons,address_effect,run_cons,sub_reg,run_cons,address_effect,
    run_cons,move_effect,run_cons,address_effect]
  refine ⟨rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl,sub,rfl,rfl⟩
  change s.pc + 4 + 4 + 4 + 4 + 4 + 4 + 4 = _
  simp [pc,BitVec.add_assoc]

theorem digest_events (l : LinkLayout) (pc : s.pc = base + 0x90) :
    decodedEvents (digestArgs ++ [branch l .digest]) s =
      [observation (s.pc) (s.pc + 4) s.sp s.sp,
       observation (s.pc + 4) (s.pc + 4 + 4) s.sp s.sp,
       observation (s.pc + 4 + 4) (s.pc + 4 + 4 + 4) s.sp s.sp,
       observation (s.pc + 4 + 4 + 4) (s.pc + 4 + 4 + 4 + 4) s.sp s.sp,
       observation (s.pc + 4 + 4 + 4 + 4) (s.pc + 4 + 4 + 4 + 4 + 4) s.sp s.sp,
       observation (s.pc + 4 + 4 + 4 + 4 + 4) (s.pc + 4 + 4 + 4 + 4 + 4 + 4) s.sp s.sp,
       observation (s.pc + 4 + 4 + 4 + 4 + 4 + 4) (target l base .digest) s.sp s.sp] := by
  have ip : (runDecoded (digestArgs ++ [branch l .digest]) s).pc = target l base .digest := by
    rw [digest_call l pc];rfl
  rw [← ip]
  rfl

theorem sign_call (l : LinkLayout) (pc : s.pc = base + 0xac) :
    runDecoded (signArgs ++ [branch l .sign]) s = child l base .sign (runDecoded signArgs s) := by
  rw [Crypto.Poly1305.ARM64.run_append]
  apply call_effect
  change s.pc + 4 + 4 + 4 = _
  simp [pc,BitVec.add_assoc,site]

theorem sign_args (l : LinkLayout) (pc : s.pc = base + 0xac) :
    let t := runDecoded (signArgs ++ [branch l .sign]) s
    t.pc = target l base .sign ∧ t.readReg64 .lr = base + 0xbc ∧
    t.status = s.status ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.readReg64 .x19 = s.readReg64 .x19 ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧ t.readReg64 .x0 = s.readReg64 .x19 ∧ t.readReg64 .x1 = s.sp + 1776 ∧
    t.readReg64 .x2 = s.sp + 1712 := by
  rw [sign_call l pc]
  rw [signArgs,run_cons,address_effect,run_cons,address_effect,run_cons,address_effect]
  refine ⟨rfl,?_,rfl,rfl,rfl,rfl,rfl,BitVec.add_zero _,rfl,rfl⟩
  change s.pc + 4 + 4 + 4 + 4 = _
  simp [pc,BitVec.add_assoc]

theorem sign_events (l : LinkLayout) (pc : s.pc = base + 0xac) :
    decodedEvents (signArgs ++ [branch l .sign]) s =
      [observation (s.pc) (s.pc + 4) s.sp s.sp,
       observation (s.pc + 4) (s.pc + 4 + 4) s.sp s.sp,
       observation (s.pc + 4 + 4) (s.pc + 4 + 4 + 4) s.sp s.sp,
       observation (s.pc + 4 + 4 + 4) (target l base .sign) s.sp s.sp] := by
  have ip : (runDecoded (signArgs ++ [branch l .sign]) s).pc = target l base .sign := by
    rw [sign_call l pc];rfl
  rw [← ip]
  rfl

theorem signature_call (l : LinkLayout) (pc : s.pc = base + 0xdc) :
    runDecoded (signatureArgs ++ [branch l .signature]) s = child l base .signature (runDecoded signatureArgs s) := by
  rw [Crypto.Poly1305.ARM64.run_append]
  apply call_effect
  change s.pc + 4 + 4 = _
  simp [pc,BitVec.add_assoc,site]

theorem signature_args (l : LinkLayout) (pc : s.pc = base + 0xdc) :
    let t := runDecoded (signatureArgs ++ [branch l .signature]) s
    t.pc = target l base .signature ∧ t.readReg64 .lr = base + 0xe8 ∧
    t.status = s.status ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.readReg64 .x19 = s.readReg64 .x19 ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧ t.readReg64 .x0 = s.readReg64 .x0 ∧ t.readReg64 .x1 = s.sp + 1712 ∧
    t.readReg64 .x2 = 64 := by
  rw [signature_call l pc]
  rw [signatureArgs,run_cons,address_effect]
  refine ⟨rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  change s.pc + 4 + 4 + 4 = _
  simp [pc,BitVec.add_assoc]

theorem signature_events (l : LinkLayout) (pc : s.pc = base + 0xdc) :
    decodedEvents (signatureArgs ++ [branch l .signature]) s =
      [observation (s.pc) (s.pc + 4) s.sp s.sp,
       observation (s.pc + 4) (s.pc + 4 + 4) s.sp s.sp,
       observation (s.pc + 4 + 4) (target l base .signature) s.sp s.sp] := by
  have ip : (runDecoded (signatureArgs ++ [branch l .signature]) s).pc = target l base .signature := by
    rw [signature_call l pc];rfl
  rw [← ip]
  rfl

end Discv5.RecordBuild.ARM64
