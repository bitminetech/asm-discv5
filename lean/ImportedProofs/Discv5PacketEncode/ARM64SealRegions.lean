import ImportedProofs.Discv5PacketEncode.ARM64MaskRegions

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

structure MaskHost (base : BitVec 64) (cpu : Arm64.State) : Prop where
  pc : cpu.pc = CtrRoutine.wrapper.address base
  live : cpu.status = .Running
  code : CtrCodeLoaded base cpu.mem
  literals : CtrLiteralsLoaded base cpu.mem
  permissions : ScopedPermissions (wrapperScope base cpu 520 520) cpu.mem

theorem mask_placement {s : Arm64.State} {image : BitVec 64 → Prop} {link : BitVec 64}
    (site : MaskSite l f link s) (w : Workspace l f i image)
    (arch : f.isa = .arm64) (sizes : Buffers l i a)
    (data : MaskData s.mem l f i a)
    (grants : MaskGrants s.mem l f)
    (host : MaskHost base s) : MaskPlacement base s :=
  ⟨mask_regions site w arch sizes data grants,
   host.pc,host.live,host.code,host.literals,host.permissions⟩

end Mask

section Seal
open Arm64
open Crypto.Baseline
open Crypto.HMACSHA256 (EncodedByteList stackRegion)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.AES128CTR.ARM64 (CtrRoutine NativeReturn literalAddress)
open Crypto.AES128GCMAE.ARM64

structure SealHost (base : BitVec 64) (cpu : Arm64.State) (l : Layout) : Prop where
  pc : cpu.pc = base
  live : cpu.status = .Running
  images : CodeLoaded base cpu.mem
  linkAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  permissions : ScopedPermissions (scope base cpu l.message.bytes 536 1304) cpu.mem

structure SealGrants (m : Arm64.Memory) (l : Layout) (f : Discv5.PacketEncode.Frame) : Prop where
  keyRead : ∀ p, l.secret.Contains p → m.canRead p 1 = true
  nonceRead : ∀ p, l.nonceBlock.Contains p → m.canRead p 1 = true
  inputRead : ∀ p, l.message.Contains p → m.canRead p 1 = true
  aadRead : ∀ p, l.output.Contains p → m.canRead p 1 = true
  outputRead : ∀ p, f.ciphertext.Contains p → m.canRead p 1 = true
  outputWrite : ∀ p, f.ciphertext.Contains p → m.canWrite p 1 = true
  stackRead : ∀ p, f.gcm.Contains p → m.canRead p 1 = true
  stackWrite : ∀ p, f.gcm.Contains p → m.canWrite p 1 = true

theorem seal_placement {s : Arm64.State} {image : BitVec 64 → Prop} {link : BitVec 64}
    (site : SealSite l f link s) (w : Workspace l f i image)
    (arch : f.isa = .arm64) (loaded : ∀ p, sealImage base p → image p)
    (grants : SealGrants s.mem l f) (host : SealHost base s l) :
    SealPlacement base s l := by
  obtain ⟨_,nonceIn,aadIn,_⟩ := w.valid.cipher_regions
  obtain ⟨key,iv,msg,aad,cipher,stack⟩ := site.regions w.stack arch
  obtain ⟨_,_,available,aligned⟩ := crypto_stack w.stack arch s site.stack
  refine ⟨host.pc,
    host.live,
    host.images,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    available,
    aligned,
    host.linkAligned,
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
  · rw [stack,cipher]
    exact w.stack.area_disjoint (j := 0) (k := 4) (by decide)

end Seal

end Discv5.PacketEncode.ARM64
