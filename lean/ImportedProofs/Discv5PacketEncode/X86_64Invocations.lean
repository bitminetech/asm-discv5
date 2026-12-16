import ImportedProofs.Discv5PacketEncode.Loans
import ImportedProofs.Discv5PacketEncode.X86_64Ciphers

namespace Discv5.PacketEncode.X86_64
open EthLibPacket.Networking.Discv5

set_option maxRecDepth 26000
set_option maxHeartbeats 3200000

variable {l : Layout} {i : Input} {a : Authdata} {base : BitVec 64} {f : Discv5.PacketEncode.Frame}

section Mask
open X86 Crypto.Baseline
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (byteView savedReg)
open Crypto.ChaCha20 (atByte)
open Crypto.AES128CTR.X86_64

/-- Native placement, code, and memory rights for the packet's fixed work areas. -/
structure MaskPlacement (base : BitVec 64) (authority : Authority) (cpu : X86.Cpu) : Prop where
  regions : WrapperCallRegions base authority cpu 520 520
  pc : cpu.rip = wrapperPC base 0
  live : cpu.ms = none
  link : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  image : canonicalSpan base (literalsOffset + literals.size)
  code : CtrCodeLoaded base cpu
  codeRights : CtrCodeAuthority base authority
  literals : CtrLiteralsLoaded base cpu.mem
  permissions : ScopedAuthority (wrapperScope base cpu 520 520) authority

theorem mask_call {authority : Authority} {cpu : X86.Cpu} (sizes : Buffers l i a)
    (platform : MaskPlacement base authority cpu)
    (data : MaskData (byteView cpu.mem) l f i a)
    (arg0 : cpu.regs.get .rdi = l.dest)
    (arg1 : cpu.regs.get .rsi = l.head)
    (arg2 : cpu.regs.get .rdx = f.plain.base)
    (arg3 : cpu.regs.get .rcx = f.masked.base) :
    ∃ call : WrapperInvocation base, call.cpu = cpu ∧ call.authority = authority ∧ call.inputExtent = 520 ∧
      call.outputExtent = 520 ∧ MaskArguments call i a := by
  have capacity : (wrapperOutputCapacity cpu).toNat = 520 := by
    have word := data.capacity
    rw [← arg3] at word
    rw [← Crypto.X86_64.byteView_read64] at word
    change (wrapperOutputCapacity cpu) = 520#64 at word
    rw [word]
    rfl
  let call : WrapperInvocation base := {
    cpu := cpu
    authority := authority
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
    live := platform.live
    link := platform.link
    image := platform.image
    code := platform.code
    codeRights := platform.codeRights
    literals := platform.literals
    permissions := platform.permissions
  }
  have iv : call.counter = i.iv := by
    apply Vector.ext
    intro j hj
    simp only [WrapperInvocation.counter,call,Vector.getElem_ofFn]
    rw [arg1]
    have octet := data.iv.vector ⟨j,hj⟩
    change UInt8.ofBitVec ((byteView cpu.mem).read8 (l.head + BitVec.ofNat 64 j)) = _
    rw [octet]
    rfl
  exact ⟨call,rfl,rfl,rfl,rfl,rfl,iv,rfl,capacity⟩

end Mask

section Seal
open X86 Crypto.Baseline
open Crypto.HMACSHA256 (EncodedByteList regionSlice stackRegion)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.X86_64 (Readable Writable)
open Crypto.X86_64 (byteView platformState savedReg)
open Crypto.AES128CTR.X86_64 (CtrLiteralsLoaded CtrLiteralsAuthority canonicalSpan literalRegion literalsOffset literals)
open Crypto.AES128GCMAE.X86_64

/-- Native placement, code, and memory rights for the packet's fixed work areas. -/
structure SealPlacement (base : BitVec 64) (authority : Authority) (cpu : X86.Cpu) (l : Layout) : Prop where
  pc : cpu.rip = wrapperPC base 0
  live : cpu.ms = none
  direction : cpu.flags.df = false
  link : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  images : ImagesLoaded base cpu
  imagesAllowed : ImagesAllowed base authority
  imageValid : ∀ image, (imageRegion base image).Valid
  aesSpan : canonicalSpan (aesBase base) (literalsOffset + literals.size)
  literalsLoaded : CtrLiteralsLoaded (aesBase base) cpu.mem
  literalsAllowed : CtrLiteralsAuthority (aesBase base) authority
  keyAccess : ReadRegion authority (keyBuffer cpu)
  ivAccess : ReadRegion authority (ivBuffer cpu)
  inputAccess : ReadRegion authority (inputBuffer cpu l.message.bytes)
  aadAccess : ReadRegion authority (aadBuffer cpu 536)
  returnAccess : ReadRegion authority (returnSlot cpu)
  outputAccess : WriteRegion authority (outputBuffer cpu 1304)
  stackAccess : WriteRegion authority (callStack cpu)
  stackAvailable : 1536 ≤ (cpu.regs.get .rsp).toNat
  stackOutput : (callStack cpu).Disjoint (outputBuffer cpu 1304)
  separate : ∀ p, (callScope base cpu l.message.bytes 536 1304).exclusive p →
    ¬(callScope base cpu l.message.bytes 536 1304).shared p
  permissions : ScopedAuthority (callScope base cpu l.message.bytes 536 1304) authority
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8

theorem seal_call {authority : Authority} {cpu : X86.Cpu} (valid : l.Valid i) (sizes : Buffers l i a)
    (platform : SealPlacement base authority cpu l)
    (data : SealData (byteView cpu.mem) l f i a)
    (arg0 : cpu.regs.get .rdi = l.key)
    (arg1 : cpu.regs.get .rsi = l.head + 16#64)
    (arg2 : cpu.regs.get .rdx = l.message.base)
    (arg3 : cpu.regs.get .rcx = l.output.base)
    (arg4 : cpu.regs.get .r8 = f.ciphertext.base) :
    ∃ call : Invocation base, call.cpu = cpu ∧ call.authority = authority ∧ call.inputExtent = l.message.bytes ∧
      call.aadExtent = 536 ∧ call.outputExtent = 1304 ∧ SealArguments call l i a := by
  have capacity : (wrapperOutputCapacity cpu).toNat = 1304 := by
    have word := data.capacity
    rw [← arg4] at word
    rw [← Crypto.X86_64.byteView_read64] at word
    change (wrapperOutputCapacity cpu) = 1304#64 at word
    rw [word]
    rfl
  let call : Invocation base := {
    cpu := cpu
    authority := authority
    inputExtent := l.message.bytes
    aadExtent := 536
    outputExtent := 1304
    key := i.key
    iv := i.nonce
    plaintext := l.messageList i
    associated := aadList i a
    pc := platform.pc
    live := platform.live
    direction := platform.direction
    link := platform.link
    images := platform.images
    imagesAllowed := platform.imagesAllowed
    imageValid := platform.imageValid
    aesSpan := platform.aesSpan
    literalsLoaded := platform.literalsLoaded
    literalsAllowed := platform.literalsAllowed
    inputLayout := valid.messageLayout
    aadLayout := sizes.aad
    inputSize := le_rfl
    aadSize := le_rfl
    inputEncoding := by rw [inputBuffer]; change EncodedByteList (byteView cpu.mem) (cpu.regs.get .rdx) _; rw [arg2]; exact data.input
    aadEncoding := by
      change EncodedByteList (byteView cpu.mem) (cpu.regs.get .rcx) _
      rw [arg3]
      exact data.aad
    keyEncoding := by
      intro j
      change (byteView cpu.mem).read8 (cpu.regs.get .rdi + BitVec.ofNat 64 j.val) = _
      rw [arg0]
      exact data.key.vector j
    ivEncoding := by
      intro j
      change (byteView cpu.mem).read8 (cpu.regs.get .rsi + BitVec.ofNat 64 j.val) = _
      rw [arg1]
      exact data.iv.vector j
    keyAccess := platform.keyAccess
    ivAccess := platform.ivAccess
    inputAccess := platform.inputAccess
    aadAccess := platform.aadAccess
    returnAccess := platform.returnAccess
    outputAccess := platform.outputAccess
    stackAccess := platform.stackAccess
    headers := by decide
    capacity := capacity.le
    stackAvailable := platform.stackAvailable
    stackOutput := platform.stackOutput
    separate := platform.separate
    permissions := platform.permissions
    stackAligned := platform.stackAligned
  }
  exact ⟨call,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,capacity⟩

end Seal

end Discv5.PacketEncode.X86_64
