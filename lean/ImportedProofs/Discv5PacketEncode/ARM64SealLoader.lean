import ImportedProofs.Discv5PacketEncode.ARM64SealAt

namespace Discv5.PacketEncode.ARM64

open EthLibPacket.Networking.Discv5
open Crypto.Baseline (CallAccess DataRace)
open Crypto.ARM64.Linked (LinkedSchedule)
open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline
open Crypto.HMACSHA256 (EncodedByteList stackRegion)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.AES128CTR.ARM64 (CtrRoutine NativeReturn literalAddress)
open Crypto.AES128GCMAE.ARM64


structure SealLoader (base : BitVec 64) (cpu : Arm64.State) : Prop where
  images : CodeLoaded base cpu.mem

theorem seal_loaded {l : Layout} {f : Discv5.PacketEncode.Frame}
    {base ret : BitVec 64} {child : State}
    (images : SealLoader base child)
    (site : SealSite l f ret child) (pc : child.pc = base) (live : child.status = .Running)
    (aligned : ret.toNat % 4 = 0)
    : SealPlatform base child :=
  ⟨pc,
    live,
    images.images,
    by rw [site.link]; exact aligned⟩

end Discv5.PacketEncode.ARM64
