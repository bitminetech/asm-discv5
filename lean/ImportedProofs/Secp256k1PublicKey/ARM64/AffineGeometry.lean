import ImportedProofs.Secp256k1PublicKey.ARM64.PreparedEntry

namespace Discv5.Imported.Secp256k1PublicKey.ARM64

open Arm64 (State)
open Crypto.Baseline (Region)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256 (stackRegion regionSlices_disjoint)
open Secp256k1PointAffine.ARM64 (callStack callOutput callInput callImage fieldRecord exponentRecord)

def affineImageRegion (base : Addr) : Region := ⟨affineBase base, 0x738⟩

structure AffineEntryEffect (base : Addr) (before after : State) : Prop where
  pc : after.pc = affineBase base
  link : after.readReg64 .lr = base + 0xec#64
  stack : after.sp = before.sp
  live : after.status = before.status
  input : after.readReg64 .x1 = before.sp + 128#64
  output : after.readReg64 .x0 = before.sp + 224#64
  memory : after.mem = before.mem

private theorem temporary_registers (s : State) :
    (execute affineBranch s).readReg64 .x0 = s.readReg64 .x0 ∧
    (execute affineBranch s).readReg64 .x1 = s.readReg64 .x1 ∧
    (execute affineBranch s).status = s.status := by
  simp [affineBranch, execute, Arm64.execInstWithSvc, Arm64.State.readReg64, Arm64.State.writeReg64,
    Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write]

theorem affine_entry_effect {base : Addr} {s : State} (pc : s.pc = base + 0xe0#64) :
    AffineEntryEffect base s (enterAffine s) := by
  let site := affineSite s
  have args := affine_arguments s
  have sitePC : site.pc = base + BitVec.ofNat 64 affineCall := by
    rw [show site.pc = _ from args.pc, pc]
    simp [affineCall, BitVec.add_assoc]
  have call := affine_branch base site sitePC
  have regs := temporary_registers site
  exact ⟨call.1, call.2.1, call.2.2.2.trans args.stack, regs.2.2.trans args.live,
    regs.2.1.trans args.point, regs.1.trans args.dst, call.2.2.1.trans args.memory⟩

structure AffineLayout (base : Addr) (initial before after : State) : Prop where
  stack : callStack after = stackRegion (initial.sp - 384#64) 320
  input : callInput after = ⟨initial.sp - 384#64 + BitVec.ofNat 64 128, 96⟩
  output : callOutput after = ⟨initial.sp - 384#64 + BitVec.ofNat 64 224, 64⟩
  image : callImage after = affineImageRegion base
  field : fieldRecord after = Secp256k1PointMul.ARM64.modulus (mulBase base)
  exponent : exponentRecord after = ⟨base + 0x1c98#64, 32⟩

theorem AffineEntryEffect.layout {base : Addr} {initial before after : State}
    (h : AffineEntryEffect base before after) (sp : before.sp = initial.sp - 384#64) :
    AffineLayout base initial before after := by
  constructor
  · rw [callStack, h.stack, sp]
  · rw [callInput, h.input, sp]
  · rw [callOutput, h.output, sp]
  · rw [callImage, h.pc, affineImageRegion]
  · simp [fieldRecord, callImage, h.pc, affineBase, affineOffset, Secp256k1PointAffine.ARM64.modulusOffset,
      mulBase, mulOffset, Secp256k1PointMul.ARM64.modulus, Secp256k1PointMul.ARM64.modulusOffset,
      Crypto.HMACSHA256.regionSlice, BitVec.add_assoc]
  · simp [exponentRecord, callImage, h.pc, affineBase, affineOffset, Secp256k1PointAffine.ARM64.exponentOffset,
      Crypto.HMACSHA256.regionSlice, BitVec.add_assoc]

end Discv5.Imported.Secp256k1PublicKey.ARM64
