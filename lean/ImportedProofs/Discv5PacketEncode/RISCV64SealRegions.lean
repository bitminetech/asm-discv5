import ImportedProofs.Discv5PacketEncode.RISCV64MaskRegions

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

structure MaskHost (base : BitVec 64) (cpu : Crypto.RISCV64.CPU) where
  pc : cpu.pc = wrapperPC base 0
  aligned : base.toNat % 2 = 0
  link : (cpu.reg 1#5).toNat % 2 = 0
  code : CtrCodeLoaded base cpu.mem
  executable : CodeExecutable base cpu
  literals : CtrLiteralsLoaded base cpu.mem
  permissions : ScopedPermissions (wrapperScope base cpu 520 520) cpu.mem
  platform : CtrBoard base cpu (wrapperScope base cpu 520 520)

theorem mask_placement {s : Crypto.RISCV64.CPU} {image : BitVec 64 → Prop} {link : BitVec 64}
    (site : MaskSite l f link s) (w : Workspace l f i image)
    (arch : f.isa = .riscv64) (sizes : Buffers l i a)
    (data : MaskData s.mem l f i a)
    (grants : MaskGrants s.mem l f)
    (loaded : ∀ p, maskImage base p → image p)
    (constantValid : (constantRegion base).Valid)
    (constantAligned : (constantRegion base).base.toNat % 8 = 2)
    (constants : ∀ p, (constantRegion base).Contains p → s.mem.canRead p 1 = true)
    (host : MaskHost base s) :
    ∃ placed : MaskPlacement base s, placed.platform = host.platform :=
  ⟨⟨mask_regions site w arch sizes data grants loaded constantValid constantAligned constants,
   host.pc,host.aligned,host.link,host.code,host.executable,host.literals,host.permissions,host.platform⟩,rfl⟩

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

structure SealHost (base : BitVec 64) (machine : Machine) (cpu : Crypto.RISCV64.CPU) (l : Layout) : Prop where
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
  constantAccess : Readable cpu.mem (constantRegion (aesBase base))
  constantAligned : (constantRegion (aesBase base)).base.toNat % 8 = 2
  permissions : ScopedPermissions (callScope base cpu l.message.bytes 536 1304) cpu.mem

structure SealGrants (m : Arm64.Memory) (l : Layout) (f : Discv5.PacketEncode.Frame) : Prop where
  keyRead : ∀ p, l.secret.Contains p → m.canRead p 1 = true
  nonceRead : ∀ p, l.nonceBlock.Contains p → m.canRead p 1 = true
  inputRead : ∀ p, l.message.Contains p → m.canRead p 1 = true
  aadRead : ∀ p, l.output.Contains p → m.canRead p 1 = true
  outputRead : ∀ p, f.ciphertext.Contains p → m.canRead p 1 = true
  outputWrite : ∀ p, f.ciphertext.Contains p → m.canWrite p 1 = true
  stackRead : ∀ p, f.gcm.Contains p → m.canRead p 1 = true
  stackWrite : ∀ p, f.gcm.Contains p → m.canWrite p 1 = true

theorem seal_placement {s : Crypto.RISCV64.CPU} {image : BitVec 64 → Prop} {link : BitVec 64}
    {machine : Machine} (site : SealSite l f link s) (w : Workspace l f i image)
    (arch : f.isa = .riscv64) (loaded : ∀ p, sealImage base p → image p)
    (grants : SealGrants s.mem l f) (host : SealHost base machine s l) :
    SealPlacement base machine s l := by
  obtain ⟨_,nonceIn,aadIn,_⟩ := w.valid.cipher_regions
  obtain ⟨key,iv,msg,aad,cipher,stack⟩ := site.regions w.stack arch
  obtain ⟨_,_,available,aligned⟩ := crypto_stack w.stack arch s site.stack
  refine ⟨host.pc,
    host.aligned,
    host.link,
    host.board,
    host.view,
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
    host.ram,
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

end Seal

end Discv5.PacketEncode.RISCV64
