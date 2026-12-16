import ImportedProofs.Discv5PacketEncode.X86_64SealAt

namespace Discv5.PacketEncode.X86_64

open EthLibPacket.Networking.Discv5
open Crypto.Baseline (CallAccess DataRace)
open Crypto.X86_64.Linked (LinkedSchedule)
open X86 Crypto.Baseline
open Crypto.HMACSHA256 (EncodedByteList regionSlice stackRegion)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.X86_64 (Readable Writable)
open Crypto.X86_64 (byteView platformState savedReg)
open Crypto.AES128CTR.X86_64 (CtrLiteralsLoaded CtrLiteralsAuthority canonicalSpan literalRegion literalsOffset literals)
open Crypto.AES128GCMAE.X86_64


structure SealLoader (base : BitVec 64) (authority : Authority) (cpu : X86.Cpu) : Prop where
  images : ImagesLoaded base cpu
  imagesAllowed : ImagesAllowed base authority
  imageValid : ∀ image, (imageRegion base image).Valid
  aesSpan : canonicalSpan (aesBase base) (literalsOffset + literals.size)
  literalsLoaded : CtrLiteralsLoaded (aesBase base) cpu.mem
  literalsAllowed : CtrLiteralsAuthority (aesBase base) authority

theorem seal_loaded {l : Layout} {f : Discv5.PacketEncode.Frame}
    {base ret : BitVec 64} {child : Cpu} {auth : Authority}
    (images : SealLoader base auth child)
    (site : SealSite l f ret child) (pc : child.rip = base) (live : child.ms = none)
    (canonicalRet : canonical ret = true)
    (direction : child.flags.df = false)
    : SealPlatform base auth child :=
  ⟨by simpa [wrapperPC] using pc,
    live,
    direction,
    by rw [site.link]; exact canonicalRet,
    images.images,
    images.imagesAllowed,
    images.imageValid,
    images.aesSpan,
    images.literalsLoaded,
    images.literalsAllowed⟩

end Discv5.PacketEncode.X86_64
