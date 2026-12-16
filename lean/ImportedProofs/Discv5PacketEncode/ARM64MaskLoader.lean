import ImportedProofs.Discv5PacketEncode.ARM64MaskAt

namespace Discv5.PacketEncode.ARM64

open EthLibPacket.Networking.Discv5
open Crypto.Baseline (CallAccess DataRace)
open Crypto.ARM64.Linked (LinkedSchedule)
open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (BorrowScope Region)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.AES128CTR.ARM64


structure MaskLoader (base : BitVec 64) (cpu : Arm64.State) : Prop where
  code : CtrCodeLoaded base cpu.mem
  literals : CtrLiteralsLoaded base cpu.mem

theorem mask_loaded {base : BitVec 64} {child : State}
    (images : MaskLoader base child)
    (pc : child.pc = base) (live : child.status = .Running)
    : MaskPlatform base child :=
  ⟨by simpa [CtrRoutine.address,CtrRoutine.offset,ctrOffset] using pc,
    live,
    images.code,
    images.literals⟩

end Discv5.PacketEncode.ARM64
