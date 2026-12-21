import ImportedProofs.Discv5PacketEncode.RISCV64CipherImages
import ImportedProofs.Discv5PacketEncode.LinuxSeal.Images

namespace Discv5.PacketSeal.RISCV64

open Discv5.PacketEncode
open Discv5.PacketEncode.RISCV64
open EthLibPacket.Networking.Discv5
open Crypto.AES128GCMAE.RISCV64 hiding Invocation Environment SamePublic Result

set_option maxRecDepth 35000
set_option maxHeartbeats 3600000

variable {l : Layout} {i : Input} {a : Authdata} {base : BitVec 64} {f : Discv5.PacketEncode.Frame}
open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg MemorySchedule)
open Crypto.HMACSHA256 (EncodedByteList stackRegion regionSlice)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions frameSlot)
open Crypto.Keccak256 (byteLength)
open Crypto.AES128CTR.RISCV64 (CtrRoutine CtrCodeLoaded CtrLiteralsLoaded literalAddress)

structure SealHost (base : BitVec 64) (cpu : Crypto.RISCV64.CPU) (l : Layout) : Prop where
  pc : cpu.pc = wrapperPC base 0
  aligned : base.toNat % 2 = 0
  link : (cpu.reg 1#5).toNat % 2 = 0
  wrapperCode : Code base cpu
  cipherCode : CtrCodeLoaded (aesBase base) cpu.mem
  hashCode : AES128GHASH.RV64.loaded (hashBase base) cpu
  constants : CtrLiteralsLoaded (aesBase base) cpu.mem
  wrapperPlacement : UserCode instructions base cpu.mem
  cipherPlacement : ∀ r : CtrRoutine, UserCode r.bytes (r.address (aesBase base)) cpu.mem
  hashPlacement : UserCode AES128GHASH.RV64.imageBytes (hashBase base) cpu.mem
  wrapperValid : (wrapperRegion base).Valid
  cipherValid : ∀ r : CtrRoutine, (cipherRegion base r).Valid
  hashValid : (hashRegion base).Valid
  constantAccess : Readable cpu.mem (constantRegion (aesBase base))
  constantAligned : (constantRegion (aesBase base)).base.toNat % 8 = 2
  permissions : ScopedPermissions (callScope base cpu l.message.bytes 536 1304) cpu.mem

structure SealArguments (call : Invocation base) (l : Layout) (i : Input) (a : Authdata) : Prop where
  key : call.key = i.key
  nonce : call.iv = i.nonce
  input : call.plaintext = l.messageList i
  aad : call.associated = aadList i a
  capacity : (wrapperOutputCapacity call.cpu).toNat = 1304

/-- Native placement, code, and memory rights for the packet's fixed work areas. -/
structure SealPlacement (base : BitVec 64) (cpu : Crypto.RISCV64.CPU) (l : Layout) : Prop where
  pc : cpu.pc = wrapperPC base 0
  aligned : base.toNat % 2 = 0
  link : (cpu.reg 1#5).toNat % 2 = 0
  wrapperCode : Code base cpu
  cipherCode : CtrCodeLoaded (aesBase base) cpu.mem
  hashCode : AES128GHASH.RV64.loaded (hashBase base) cpu
  constants : CtrLiteralsLoaded (aesBase base) cpu.mem
  wrapperPlacement : UserCode instructions base cpu.mem
  cipherPlacement : ∀ r : CtrRoutine, UserCode r.bytes (r.address (aesBase base)) cpu.mem
  hashPlacement : UserCode AES128GHASH.RV64.imageBytes (hashBase base) cpu.mem
  wrapperValid : (wrapperRegion base).Valid
  cipherValid : ∀ r : CtrRoutine, (cipherRegion base r).Valid
  hashValid : (hashRegion base).Valid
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

theorem seal_placement {s : Crypto.RISCV64.CPU} {image : BitVec 64 → Prop} {link : BitVec 64}
    (site : SealSite l f link s) (w : Workspace l f i image)
    (arch : f.isa = .riscv64) (loaded : ∀ p, sealImage base p → image p)
    (grants : SealGrants s.mem l f) (host : SealHost base s l) :
    SealPlacement base s l := by
  obtain ⟨_,nonceIn,aadIn,_⟩ := w.valid.cipher_regions
  obtain ⟨key,iv,msg,aad,cipher,stack⟩ := site.regions w.stack arch
  obtain ⟨_,_,available,aligned⟩ := crypto_stack w.stack arch s site.stack
  refine ⟨host.pc,
    host.aligned,
    host.link,
    host.wrapperCode,
    host.cipherCode,
    host.hashCode,
    host.constants,
    host.wrapperPlacement,
    host.cipherPlacement,
    host.hashPlacement,
    host.wrapperValid,
    host.cipherValid,
    host.hashValid,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    host.constantAccess,host.constantAligned,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    available,
    aligned,
    ?_,
    (seal_scope site w arch loaded).2,
    host.permissions⟩
  · rw [key]
    exact ⟨w.valid.secret.1,grants.keyRead⟩
  · rw [iv]
    exact ⟨nonceIn.1,grants.nonceRead⟩
  · rw [msg]
    exact ⟨w.valid.message.1,grants.inputRead⟩
  · rw [aad]
    exact ⟨aadIn.1,grants.aadRead⟩
  · rw [cipher]
    exact ⟨⟨(w.stack.area_address 4).2.1,grants.outputRead⟩,grants.outputWrite⟩
  · rw [stack]
    exact ⟨⟨(w.stack.area_address 0).2.1,grants.stackRead⟩,grants.stackWrite⟩
  · rw [site.arg0]; exact w.valid.secret.2
  · rw [site.arg1,BitVec.toNat_add]
    have span : l.head.toNat + 1064 ≤ 2^64 := w.valid.header.1
    have modulus : l.head.toNat % 8 = 0 := w.valid.header.2
    change (l.head.toNat + 16) % 2^64 % 8 = 0
    omega
  · rw [site.arg2]; exact w.valid.message.2
  · rw [site.arg3]
    have span : l.head.toNat + 1064 ≤ 2^64 := w.valid.header.1
    have modulus : l.head.toNat % 8 = 0 := w.valid.header.2
    change (l.head + 528#64).toNat % 8 = 0
    rw [BitVec.toNat_add]
    change (l.head.toNat + 528) % 2^64 % 8 = 0
    omega
  · rw [site.arg4]; exact w.stack.area_aligned 4
  · rw [stack,cipher]
    exact w.stack.area_disjoint (j := 0) (k := 4) (by decide)

theorem seal_call {cpu : Crypto.RISCV64.CPU} (valid : l.Valid i) (sizes : Buffers l i a)
    (platform : SealPlacement base cpu l)
    (data : SealData cpu.mem l f i a)
    (arg0 : cpu.reg 10#5 = l.key)
    (arg1 : cpu.reg 11#5 = l.head + 16#64)
    (arg2 : cpu.reg 12#5 = l.message.base)
    (arg3 : cpu.reg 13#5 = l.output.base)
    (arg4 : cpu.reg 14#5 = f.ciphertext.base) :
    ∃ call : Invocation base, call.cpu = cpu ∧ call.inputExtent = l.message.bytes ∧
      call.aadExtent = 536 ∧ call.outputExtent = 1304 ∧ SealArguments call l i a := by
  have capacity : (wrapperOutputCapacity cpu).toNat = 1304 := by
    have word := data.capacity
    rw [← arg4] at word
    change (wrapperOutputCapacity cpu) = 1304#64 at word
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
    aligned := platform.aligned
    link := platform.link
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
  exact ⟨call,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,capacity⟩

end Discv5.PacketSeal.RISCV64
