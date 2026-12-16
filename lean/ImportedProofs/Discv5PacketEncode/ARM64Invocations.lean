import ImportedProofs.Discv5PacketEncode.Loans
import ImportedProofs.Discv5PacketEncode.ARM64Ciphers

namespace Discv5.PacketEncode.ARM64
open EthLibPacket.Networking.Discv5

set_option maxRecDepth 26000
set_option maxHeartbeats 3200000

variable {l : Layout} {i : Input} {a : Authdata} {base : BitVec 64} {f : Discv5.PacketEncode.Frame}

section Mask
open Crypto.ARM64.Imported
open Crypto.Baseline (BorrowScope Region)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.AES128CTR.ARM64

/-- Native placement, code, and memory rights for the packet's fixed work areas. -/
structure MaskPlacement (base : BitVec 64) (cpu : Arm64.State) : Prop where
  regions : WrapperSuccessRegions cpu 520 520
  pc : cpu.pc = CtrRoutine.wrapper.address base
  live : cpu.status = .Running
  code : CtrCodeLoaded base cpu.mem
  literals : CtrLiteralsLoaded base cpu.mem
  permissions : ScopedPermissions (wrapperScope base cpu 520 520) cpu.mem

theorem mask_call {cpu : Arm64.State} (sizes : Buffers l i a)
    (platform : MaskPlacement base cpu)
    (data : MaskData cpu.mem l f i a)
    (arg0 : cpu.readReg64 .x0 = l.dest)
    (arg1 : cpu.readReg64 .x1 = l.head)
    (arg2 : cpu.readReg64 .x2 = f.plain.base)
    (arg3 : cpu.readReg64 .x3 = f.masked.base) :
    ∃ call : WrapperInvocation base, call.cpu = cpu ∧ call.inputExtent = 520 ∧
      call.outputExtent = 520 ∧ MaskArguments call i a := by
  have capacity : (outputCapacity cpu).toNat = 520 := by
    have word := data.capacity
    rw [← arg3] at word
    change (outputCapacity cpu) = 520#64 at word
    rw [word]
    rfl
  let call : WrapperInvocation base := {
    cpu := cpu
    key := maskingKey i.destination
    counter := i.iv
    input := plainList i a
    inputExtent := 520
    outputExtent := 520
    regions := platform.regions
    outputHeader := by decide
    inputLayout := sizes.plain
    inputSize := le_rfl
    inputEncoding := by rw [arg2]; exact data.input
    keyEncoding := by
      intro j
      rw [arg0]
      exact data.dest.mask_key j
    counterEncoding := by intro j;rw [arg1];exact data.iv.vector j
    pc := platform.pc
    live := platform.live
    code := platform.code
    literals := platform.literals
    permissions := platform.permissions
  }
  exact ⟨call,rfl,rfl,rfl,rfl,rfl,rfl,capacity⟩

end Mask

section Seal
open Arm64
open Crypto.Baseline
open Crypto.HMACSHA256 (EncodedByteList stackRegion)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.AES128CTR.ARM64 (CtrRoutine NativeReturn literalAddress)
open Crypto.AES128GCMAE.ARM64

/-- Native placement, code, and memory rights for the packet's fixed work areas. -/
structure SealPlacement (base : BitVec 64) (cpu : Arm64.State) (l : Layout) : Prop where
  pc : cpu.pc = base
  live : cpu.status = .Running
  images : CodeLoaded base cpu.mem
  keyAccess : Readable cpu.mem (keyBuffer cpu)
  ivAccess : Readable cpu.mem (ivBuffer cpu)
  inputAccess : Readable cpu.mem (inputBuffer cpu l.message.bytes)
  aadAccess : Readable cpu.mem (aadBuffer cpu 536)
  outputAccess : Writable cpu.mem (outputBuffer cpu 1304)
  stackAccess : Writable cpu.mem (callStack cpu)
  stackAvailable : 1536 ≤ cpu.sp.toNat
  stackAligned : cpu.sp.toNat % 16 = 0
  linkAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  stackOutput : (callStack cpu).Disjoint (outputBuffer cpu 1304)
  separate : ∀ p, (scope base cpu l.message.bytes 536 1304).exclusive p →
    ¬(scope base cpu l.message.bytes 536 1304).shared p
  permissions : ScopedPermissions (scope base cpu l.message.bytes 536 1304) cpu.mem

theorem seal_call {cpu : Arm64.State} (valid : l.Valid i) (sizes : Buffers l i a)
    (platform : SealPlacement base cpu l)
    (data : SealData cpu.mem l f i a)
    (arg0 : cpu.readReg64 .x0 = l.key)
    (arg1 : cpu.readReg64 .x1 = l.head + 16#64)
    (arg2 : cpu.readReg64 .x2 = l.message.base)
    (arg3 : cpu.readReg64 .x3 = l.output.base)
    (arg4 : cpu.readReg64 .x4 = f.ciphertext.base) :
    ∃ call : Invocation base, call.cpu = cpu ∧ call.inputExtent = l.message.bytes ∧
      call.aadExtent = 536 ∧ call.outputExtent = 1304 ∧ SealArguments call l i a := by
  have capacity : (entryCapacity cpu).toNat = 1304 := by
    have word := data.capacity
    rw [← arg4] at word
    change (entryCapacity cpu) = 1304#64 at word
    rw [word]
    rfl
  let call : Invocation base := {
    cpu := cpu
    inputExtent := l.message.bytes
    aadExtent := 536
    outputExtent := 1304
    key := i.key
    iv := i.nonce
    plaintext := l.messageList i
    associated := aadList i a
    pc := platform.pc
    live := platform.live
    images := platform.images
    inputLayout := valid.messageLayout
    aadLayout := sizes.aad
    inputSize := le_rfl
    aadSize := le_rfl
    inputEncoding := by rw [inputBuffer]; change EncodedByteList cpu.mem (cpu.readReg64 .x2) _; rw [arg2]; exact data.input
    aadEncoding := by
      change EncodedByteList cpu.mem (cpu.readReg64 .x3) _
      rw [arg3]
      exact data.aad
    keyEncoding := by
      intro j
      change cpu.mem.read8 (cpu.readReg64 .x0 + BitVec.ofNat 64 j.val) = _
      rw [arg0]
      exact data.key.vector j
    ivEncoding := by
      intro j
      change cpu.mem.read8 (cpu.readReg64 .x1 + BitVec.ofNat 64 j.val) = _
      rw [arg1]
      exact data.iv.vector j
    keyAccess := platform.keyAccess
    ivAccess := platform.ivAccess
    inputAccess := platform.inputAccess
    aadAccess := platform.aadAccess
    outputAccess := platform.outputAccess
    stackAccess := platform.stackAccess
    headers := by decide
    capacity := capacity.le
    stackAvailable := platform.stackAvailable
    stackAligned := platform.stackAligned
    linkAligned := platform.linkAligned
    stackOutput := platform.stackOutput
    separate := platform.separate
    permissions := platform.permissions
  }
  exact ⟨call,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,capacity⟩

end Seal

end Discv5.PacketEncode.ARM64
