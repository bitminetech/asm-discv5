import ImportedProofs.Discv5PacketEncode.X86_64CipherImages
import ImportedProofs.Discv5PacketEncode.X86_64CipherPeer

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

open Crypto.Poly1305.X86_64 (Readable Writable)

structure MaskPlatform (base : BitVec 64) (authority : Authority) (cpu : X86.Cpu) : Prop where
  pc : cpu.rip = wrapperPC base 0
  live : cpu.ms = none
  link : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  image : canonicalSpan base (literalsOffset + literals.size)
  code : CtrCodeLoaded base cpu
  codeRights : CtrCodeAuthority base authority
  literals : CtrLiteralsLoaded base cpu.mem
  literalRights : CtrLiteralsAuthority base authority

theorem mask_entry {s : X86.Cpu} {link : BitVec 64} {image : BitVec 64 → Prop} {auth : Authority}
    (site : MaskSite l f link s) (w : Workspace l f i image)
    (arch : f.isa = .x86_64) (sizes : Buffers l i a)
    (data : MaskData (byteView s.mem) l f i a)
    (rights : DataRights l f (Readable auth) (Writable auth))
    (loaded : ∀ p, maskImage base p → image p)
    (host : MaskPlatform base auth s) :
    let loan := wrapperScope base s 520 520
    ∃ call : WrapperInvocation base, call.cpu = s ∧ call.authority = narrow loan auth ∧
      call.inputExtent = 520 ∧ call.outputExtent = 520 ∧
      MaskArguments call i a ∧ MaskSite l f link call.cpu ∧
      Delegation (packetScope l f image) call.scope := by
  let loan := wrapperScope base s 520 520
  obtain ⟨code,literals⟩ := mask_images s host.codeRights host.literalRights
  have checked : MaskHost base (narrow loan auth) s :=
    ⟨host.pc,host.live,host.link,host.image,host.code,code,host.literals,narrow_scoped loan auth⟩
  have placed := mask_placement site w arch sizes data
    (mask_grants base site w arch rights) loaded literals checked
  obtain ⟨call,state,authority,n,k,params⟩ :=
    mask_call sizes placed data site.arg0 site.arg1 site.arg2 site.arg3
  have atCall : MaskSite l f link call.cpu := by rw [state]; exact site
  exact ⟨call,state,authority,n,k,params,atCall,
    mask_delegation call atCall w arch loaded n k⟩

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


structure SealPlatform (base : BitVec 64) (authority : Authority) (cpu : X86.Cpu) : Prop where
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

theorem seal_entry {s : X86.Cpu} {link : BitVec 64} {image : BitVec 64 → Prop} {auth : Authority}
    (site : SealSite l f link s) (w : Workspace l f i image)
    (arch : f.isa = .x86_64) (sizes : Buffers l i a)
    (data : SealData (byteView s.mem) l f i a)
    (rights : DataRights l f (Readable auth) (Writable auth))
    (loaded : ∀ p, sealImage base p → image p)
    (host : SealPlatform base auth s) :
    let loan := callScope base s l.message.bytes 536 1304
    ∃ call : Invocation base, call.cpu = s ∧ call.authority = narrow loan auth ∧
      call.inputExtent = l.message.bytes ∧ call.aadExtent = 536 ∧ call.outputExtent = 1304 ∧
      SealArguments call l i a ∧ SealSite l f link call.cpu ∧
      Delegation (packetScope l f image) call.scope := by
  let loan := callScope base s l.message.bytes 536 1304
  obtain ⟨images,literals⟩ := seal_images s l host.imagesAllowed host.imageValid host.literalsAllowed
  have checked : SealHost base (narrow loan auth) s l :=
    ⟨host.pc,host.live,host.direction,host.link,host.images,images,host.imageValid,
      host.aesSpan,host.literalsLoaded,literals,narrow_scoped loan auth⟩
  have placed := seal_placement site w arch loaded
    (seal_grants base site w arch rights) checked
  obtain ⟨call,state,authority,n,m,k,params⟩ :=
    seal_call w.valid sizes placed data site.arg0 site.arg1 site.arg2 site.arg3 site.arg4
  have atCall : SealSite l f link call.cpu := by rw [state]; exact site
  exact ⟨call,state,authority,n,m,k,params,atCall,
    seal_delegation call atCall w arch loaded n m k⟩

end Seal

end Discv5.PacketEncode.X86_64
