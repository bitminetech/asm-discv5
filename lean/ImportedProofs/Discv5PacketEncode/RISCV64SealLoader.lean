import ImportedProofs.Discv5PacketEncode.RISCV64SealAt

namespace Discv5.PacketEncode.RISCV64

open Discv5.PacketEncode
open EthLibPacket.Networking.Discv5
open Crypto.AES128GCMAE.RISCV64 hiding Invocation Environment SamePublic Result

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg MemorySchedule)
open Crypto.HMACSHA256 (EncodedByteList stackRegion regionSlice)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions frameSlot)
open Crypto.Keccak256 (byteLength)
open Crypto.AES128CTR.RISCV64 (CtrRoutine CtrCodeLoaded CtrLiteralsLoaded literalAddress)

open Discv5.PacketSeal.RISCV64 (LinuxImage UserCode)

structure SealLoader (base : BitVec 64) (cpu : Crypto.RISCV64.CPU) : Prop where
  aligned : base.toNat % 2 = 0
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

theorem seal_loaded {l : Layout} {f : Discv5.PacketEncode.Frame}
    {base ret : BitVec 64} {child : CPU}
    (images : SealLoader base child)
    (site : SealSite l f ret child) (pc : child.pc = base)
    (aligned : ret.toNat % 2 = 0)
    : LinuxImage base child :=
  ⟨by simpa [Crypto.AES128GCMAE.RISCV64.wrapperPC] using pc,
    images.aligned,
    by rw [site.link]; exact aligned,
    images.wrapperCode,
    images.cipherCode,
    images.hashCode,
    images.constants,
    images.wrapperPlacement,
    images.cipherPlacement,
    images.hashPlacement,
    images.wrapperValid,
    images.cipherValid,
    images.hashValid,
    images.constantAccess,images.constantAligned⟩

end Discv5.PacketEncode.RISCV64
