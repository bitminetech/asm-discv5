import ImportedProofs.Discv5PacketEncode.X86_64MaskAt

namespace Discv5.PacketEncode.X86_64

open EthLibPacket.Networking.Discv5
open Crypto.Baseline (CallAccess DataRace)
open Crypto.X86_64.Linked (LinkedSchedule)
open X86 Crypto.Baseline
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (byteView savedReg)
open Crypto.ChaCha20 (atByte)
open Crypto.AES128CTR.X86_64

open Crypto.Poly1305.X86_64 (Readable Writable)


structure MaskLoader (base : BitVec 64) (authority : Authority) (cpu : X86.Cpu) : Prop where
  image : canonicalSpan base (literalsOffset + literals.size)
  code : CtrCodeLoaded base cpu
  codeRights : CtrCodeAuthority base authority
  literals : CtrLiteralsLoaded base cpu.mem
  literalRights : CtrLiteralsAuthority base authority

theorem mask_loaded {l : Layout} {f : Discv5.PacketEncode.Frame}
    {base ret : BitVec 64} {child : Cpu} {auth : Authority}
    (images : MaskLoader base auth child)
    (site : MaskSite l f ret child) (pc : child.rip = base) (live : child.ms = none)
    (canonicalRet : canonical ret = true)
    : MaskPlatform base auth child :=
  ⟨by simpa [wrapperPC,ctrOffset] using pc,
    live,
    by rw [site.link]; exact canonicalRet,
    images.image,
    images.code,
    images.codeRights,
    images.literals,
    images.literalRights⟩

end Discv5.PacketEncode.X86_64
