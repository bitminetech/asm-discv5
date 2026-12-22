import ImportedProofs.Discv5PacketEncode.Loans
import ImportedProofs.Discv5PacketEncode.RISCV64Ciphers

namespace Discv5.PacketEncode.RISCV64
open EthLibPacket.Networking.Discv5

set_option maxRecDepth 26000
set_option maxHeartbeats 3200000

variable {l : Layout} {i : Input} {a : Authdata} {base : BitVec 64} {f : Discv5.PacketEncode.Frame}

section Mask
open Crypto.Baseline
open Crypto.RISCV64 (CPU)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions frameSlot)
open Crypto.ChaCha20 (atByte)
open Crypto.AES128CTR.RISCV64

/-- Native placement, code, and memory rights for the packet's fixed work areas. -/
structure MaskPlacement (base : BitVec 64) (cpu : Crypto.RISCV64.CPU) where
  regions : WrapperCallRegions base cpu 520 520
  pc : cpu.pc = wrapperPC base 0
  aligned : base.toNat % 2 = 0
  link : (cpu.reg 1#5).toNat % 2 = 0
  code : CtrCodeLoaded base cpu.mem
  executable : CodeExecutable base cpu
  literals : CtrLiteralsLoaded base cpu.mem
  permissions : ScopedPermissions (wrapperScope base cpu 520 520) cpu.mem
  platform : CtrBoard base cpu (wrapperScope base cpu 520 520)

theorem mask_call {cpu : Crypto.RISCV64.CPU} (sizes : Buffers l i a)
    (platform : MaskPlacement base cpu)
    (data : MaskData cpu.mem l f i a)
    (arg0 : cpu.reg 10#5 = l.dest)
    (arg1 : cpu.reg 11#5 = l.head)
    (arg2 : cpu.reg 12#5 = f.plain.base)
    (arg3 : cpu.reg 13#5 = f.masked.base) :
    ∃ call : WrapperInvocation base, call.cpu = cpu ∧ call.platform.machine = platform.platform.machine ∧ call.inputExtent = 520 ∧
      call.outputExtent = 520 ∧ MaskArguments call i a := by
  have capacity : (wrapperOutputCapacity cpu).toNat = 520 := by
    have word := data.capacity
    rw [← arg3] at word
    change (wrapperOutputCapacity cpu) = 520#64 at word
    rw [word]
    rfl
  let call : WrapperInvocation base := {
    cpu := cpu
    key := maskingKey i.destination
    input := plainList i a
    inputExtent := 520
    outputExtent := 520
    regions := platform.regions
    inputLayout := sizes.plain
    inputSize := le_rfl
    inputEncoding := by rw [arg2]; exact data.input
    keyEncoding := by
      intro j
      rw [arg0]
      exact data.dest.mask_key j
    pc := platform.pc
    aligned := platform.aligned
    link := platform.link
    code := platform.code
    executable := platform.executable
    literals := platform.literals
    permissions := platform.permissions
    platform := platform.platform
  }
  have iv : call.counter = i.iv := by
    apply Vector.ext
    intro j hj
    simp only [WrapperInvocation.counter,call,Vector.getElem_ofFn]
    rw [arg1]
    have octet := data.iv.vector ⟨j,hj⟩
    change UInt8.ofBitVec (cpu.mem.read8 (l.head + BitVec.ofNat 64 j)) = _
    rw [octet]
    rfl
  exact ⟨call,rfl,rfl,rfl,rfl,rfl,iv,rfl,capacity⟩

end Mask

section Seal
open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg MemorySchedule)
open Crypto.RISCV64.SailPort (Machine ScalarBoard StateAgrees SystemRegistersAgree ChunkCodePlacement RAMWindow)
open Crypto.HMACSHA256 (EncodedByteList stackRegion regionSlice)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions frameSlot)
open Crypto.Keccak256 (byteLength)
open Crypto.AES128CTR.RISCV64 (CtrRoutine CtrCodeLoaded CtrLiteralsLoaded literalAddress)
open Crypto.AES128GCMAE.RISCV64

/-- Native placement, code, and memory rights for the packet's fixed work areas. -/
structure SealPlacement (base : BitVec 64) (machine : Machine) (cpu : Crypto.RISCV64.CPU) (l : Layout) : Prop where
  pc : cpu.pc = wrapperPC base 0
  aligned : base.toNat % 2 = 0
  link : (cpu.reg 1#5).toNat % 2 = 0
  board : ScalarBoard machine
  view : StateAgrees machine cpu
  wrapperCode : Code base cpu
  cipherCode : CtrCodeLoaded (aesBase base) cpu.mem
  hashCode : AES128GHASH.RV64.loaded (hashBase base) cpu
  constants : CtrLiteralsLoaded (aesBase base) cpu.mem
  wrapperPlacement : ChunkCodePlacement instructions base cpu.mem
  cipherPlacement : ∀ r : CtrRoutine, ChunkCodePlacement r.bytes (r.address (aesBase base)) cpu.mem
  hashPlacement : ChunkCodePlacement AES128GHASH.RV64.imageBytes (hashBase base) cpu.mem
  wrapperValid : (wrapperRegion base).Valid
  cipherValid : ∀ r : CtrRoutine, (cipherRegion base r).Valid
  hashValid : (hashRegion base).Valid
  ram : ∀ p, (callScope base cpu l.message.bytes 536 1304).protected p → RAMWindow p 1
  keyAccess : Readable cpu.mem (keyBuffer cpu)
  ivAccess : Readable cpu.mem (ivBuffer cpu)
  inputAccess : Readable cpu.mem (inputBuffer cpu l.message.bytes)
  aadAccess : Readable cpu.mem (aadBuffer cpu 536)
  outputAccess : Writable cpu.mem (outputBuffer cpu 1304)
  stackAccess : Writable cpu.mem (callStack cpu)
  constantAccess : Readable cpu.mem (constantRegion (aesBase base))
  constantAligned : (constantRegion (aesBase base)).base.toNat % 8 = 2
  keyAligned : (cpu.reg 10#5).toNat % 8 = 0
  ivAligned : (cpu.reg 11#5).toNat % 8 = 0
  inputAligned : (cpu.reg 12#5).toNat % 8 = 0
  aadAligned : (cpu.reg 13#5).toNat % 8 = 0
  outputAligned : (cpu.reg 14#5).toNat % 8 = 0
  stackAvailable : 1600 ≤ (cpu.reg 2#5).toNat
  stackAligned : (cpu.reg 2#5).toNat % 16 = 0
  stackOutput : (callStack cpu).Disjoint (outputBuffer cpu 1304)
  separate : ∀ p, (callScope base cpu l.message.bytes 536 1304).exclusive p →
    ¬(callScope base cpu l.message.bytes 536 1304).shared p
  permissions : ScopedPermissions (callScope base cpu l.message.bytes 536 1304) cpu.mem

theorem seal_call {machine : Machine} {cpu : Crypto.RISCV64.CPU} (valid : l.Valid i) (sizes : Buffers l i a)
    (platform : SealPlacement base machine cpu l)
    (data : SealData cpu.mem l f i a)
    (arg0 : cpu.reg 10#5 = l.key)
    (arg1 : cpu.reg 11#5 = l.head + 16#64)
    (arg2 : cpu.reg 12#5 = l.message.base)
    (arg3 : cpu.reg 13#5 = l.output.base)
    (arg4 : cpu.reg 14#5 = f.ciphertext.base) :
    ∃ call : Invocation base, call.cpu = cpu ∧ call.machine = machine ∧ call.inputExtent = l.message.bytes ∧
      call.aadExtent = 536 ∧ call.outputExtent = 1304 ∧ SealArguments call l i a := by
  have capacity : (wrapperOutputCapacity cpu).toNat = 1304 := by
    have word := data.capacity
    rw [← arg4] at word
    change (wrapperOutputCapacity cpu) = 1304#64 at word
    rw [word]
    rfl
  let call : Invocation base := {
    cpu := cpu
    machine := machine
    inputExtent := l.message.bytes
    aadExtent := 536
    outputExtent := 1304
    key := i.key
    iv := i.nonce
    plaintext := l.messageList i
    associated := aadList i a
    pc := platform.pc
    aligned := platform.aligned
    link := platform.link
    board := platform.board
    view := platform.view
    wrapperCode := platform.wrapperCode
    cipherCode := platform.cipherCode
    hashCode := platform.hashCode
    constants := platform.constants
    wrapperPlacement := platform.wrapperPlacement
    cipherPlacement := platform.cipherPlacement
    hashPlacement := platform.hashPlacement
    wrapperValid := platform.wrapperValid
    cipherValid := platform.cipherValid
    hashValid := platform.hashValid
    ram := platform.ram
    inputLayout := valid.messageLayout
    aadLayout := sizes.aad
    inputSize := le_rfl
    aadSize := le_rfl
    inputEncoding := by rw [inputBuffer]; change EncodedByteList cpu.mem (cpu.reg 12#5) _; rw [arg2]; exact data.input
    aadEncoding := by
      change EncodedByteList cpu.mem (cpu.reg 13#5) _
      rw [arg3]
      exact data.aad
    keyEncoding := by
      intro j
      change cpu.mem.read8 (cpu.reg 10#5 + BitVec.ofNat 64 j.val) = _
      rw [arg0]
      exact data.key.vector j
    ivEncoding := by
      intro j
      change cpu.mem.read8 (cpu.reg 11#5 + BitVec.ofNat 64 j.val) = _
      rw [arg1]
      exact data.iv.vector j
    keyAccess := platform.keyAccess
    ivAccess := platform.ivAccess
    inputAccess := platform.inputAccess
    aadAccess := platform.aadAccess
    outputAccess := platform.outputAccess
    stackAccess := platform.stackAccess
    constantAccess := platform.constantAccess
    constantAligned := platform.constantAligned
    keyAligned := platform.keyAligned
    ivAligned := platform.ivAligned
    inputAligned := platform.inputAligned
    aadAligned := platform.aadAligned
    outputAligned := platform.outputAligned
    headers := by decide
    capacity := capacity.le
    stackAvailable := platform.stackAvailable
    stackAligned := platform.stackAligned
    stackOutput := platform.stackOutput
    separate := platform.separate
    permissions := platform.permissions
  }
  exact ⟨call,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,capacity⟩

end Seal

end Discv5.PacketEncode.RISCV64
