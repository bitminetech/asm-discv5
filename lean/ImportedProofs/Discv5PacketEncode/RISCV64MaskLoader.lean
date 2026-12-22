import ImportedProofs.Discv5PacketEncode.RISCV64MaskAt

namespace Discv5.PacketEncode.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Baseline (CallAccess Address)
open Crypto.AES128CTR.RISCV64
open Crypto.AES128CTR (readCounter readCounter_block)
open Crypto.ChaCha20 (atByte)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (address_reconstruct allPerm_true_iff)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.SendWhoareyou.RISCV64 (ctr_decoded_width)
open Discv5.PacketEncode
open EthLibPacket.Networking.Discv5
open EthLibPacket.Cryptography.Aes (Block)

open Discv5.PacketSeal.RISCV64 (MaskImage)

structure MaskLoader (base : Addr) (s : CPU) : Prop where
  aligned : base.toNat % 2 = 0
  code : CtrCodeLoaded base s.mem
  executable : CodeExecutable base s
  literals : CtrLiteralsLoaded base s.mem
  fetch : ∀ r : CtrRoutine, s.mem.canExec (r.address base) (byteLength r.bytes + 2) = true
  constants : (constantRegion base).Valid
  constantAligned : (constantRegion base).base.toNat % 8 = 2
  readable : ∀ p, (constantRegion base).Contains p → s.mem.canRead p 1 = true

theorem mask_loaded {l : Layout} {f : Discv5.PacketEncode.Frame}
    {base ret : BitVec 64} {child : CPU}
    (images : MaskLoader base child)
    (site : MaskSite l f ret child) (pc : child.pc = base)
    (aligned : ret.toNat % 2 = 0)
    : MaskImage base child :=
  ⟨by simpa [Crypto.AES128CTR.RISCV64.wrapperPC,Crypto.AES128CTR.RISCV64.ctrOffset] using pc,
    images.aligned,
    by rw [site.link]; exact aligned,
    images.code,
    images.executable,
    images.literals,
    images.fetch,
    images.constants,
    images.constantAligned,
    images.readable⟩

end Discv5.PacketEncode.RISCV64
