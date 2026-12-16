import ImportedProofs.Discv5PacketEncode.X86_64MaskRegions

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

structure MaskHost (base : BitVec 64) (authority : Authority) (cpu : X86.Cpu) : Prop where
  pc : cpu.rip = wrapperPC base 0
  live : cpu.ms = none
  link : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  image : canonicalSpan base (literalsOffset + literals.size)
  code : CtrCodeLoaded base cpu
  codeRights : CtrCodeAuthority base authority
  literals : CtrLiteralsLoaded base cpu.mem
  permissions : ScopedAuthority (wrapperScope base cpu 520 520) authority

theorem mask_placement {s : X86.Cpu} {image : BitVec 64 → Prop} {link : BitVec 64} {auth : Authority}
    (site : MaskSite l f link s) (w : Workspace l f i image)
    (arch : f.isa = .x86_64) (sizes : Buffers l i a)
    (data : MaskData (byteView s.mem) l f i a)
    (grants : MaskGrants auth l f)
    (loaded : ∀ p, maskImage base p → image p)
    (literalGrants : CtrLiteralsAuthority base auth)
    (host : MaskHost base auth s) : MaskPlacement base auth s :=
  ⟨mask_regions site w arch sizes data grants loaded literalGrants,
   host.pc,host.live,host.link,host.image,host.code,host.codeRights,host.literals,host.permissions⟩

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

structure SealHost (base : BitVec 64) (authority : Authority) (cpu : X86.Cpu) (l : Layout) : Prop where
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
  permissions : ScopedAuthority (callScope base cpu l.message.bytes 536 1304) authority

structure SealGrants (auth : Authority) (l : Layout) (f : Discv5.PacketEncode.Frame) : Prop where
  keyRead : ∀ p, l.secret.Contains p → Readable auth p
  nonceRead : ∀ p, l.nonceBlock.Contains p → Readable auth p
  inputRead : ∀ p, l.message.Contains p → Readable auth p
  aadRead : ∀ p, l.output.Contains p → Readable auth p
  returnRead : ∀ p, f.childLink.Contains p → Readable auth p
  outputRead : ∀ p, f.ciphertext.Contains p → Readable auth p
  outputWrite : ∀ p, f.ciphertext.Contains p → Writable auth p
  stackRead : ∀ p, f.gcm.Contains p → Readable auth p
  stackWrite : ∀ p, f.gcm.Contains p → Writable auth p

theorem seal_placement {s : X86.Cpu} {image : BitVec 64 → Prop} {link : BitVec 64}
    {auth : Authority} (site : SealSite l f link s) (w : Workspace l f i image)
    (arch : f.isa = .x86_64) (loaded : ∀ p, sealImage base p → image p)
    (grants : SealGrants auth l f) (host : SealHost base auth s l) :
    SealPlacement base auth s l := by
  obtain ⟨_,nonceIn,aadIn,_⟩ := w.valid.cipher_regions
  obtain ⟨key,iv,msg,aad,cipher,stack,slot⟩ := site.regions w.stack arch
  obtain ⟨_,_,available,aligned,_⟩ := crypto_stack w.stack arch s site.stack
  refine ⟨host.pc,
    host.live,
    host.direction,
    host.link,
    host.images,
    host.imagesAllowed,
    host.imageValid,
    host.aesSpan,
    host.literalsLoaded,
    host.literalsAllowed,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    available,
    ?_,
    (seal_scope site w arch loaded).2,
    host.permissions,
    aligned⟩
  · rw [key]
    exact ⟨w.valid.secret.1,grants.keyRead⟩
  · rw [iv]
    exact ⟨nonceIn.1,grants.nonceRead⟩
  · rw [msg]
    exact ⟨w.valid.message.1,grants.inputRead⟩
  · rw [aad]
    exact ⟨aadIn.1,grants.aadRead⟩
  · rw [slot]
    exact ⟨(w.stack.area_address 1).2.1,grants.returnRead⟩
  · rw [cipher]
    exact ⟨⟨(w.stack.area_address 4).2.1,grants.outputRead⟩,grants.outputWrite⟩
  · rw [stack]
    exact ⟨⟨(w.stack.area_address 0).2.1,grants.stackRead⟩,grants.stackWrite⟩
  · rw [stack,cipher]
    exact w.stack.area_disjoint (j := 0) (k := 4) (by decide)

end Seal

end Discv5.PacketEncode.X86_64
