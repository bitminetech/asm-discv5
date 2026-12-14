import ImportedProofs.Discv5PacketDecode.RISCV64.IVResources
import ImportedProofs.Discv5PacketDecode.RISCV64.MaskCtrStage

namespace Discv5.PacketDecode.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Reference (ByteList)
open Crypto.HMACSHA256 (EncodedByteList)
open Discv5.LogDistance.RISCV64 (Site)
open Discv5.Reseed.RISCV64 (sameExec TranslatedMemory VirtualState PeerPlatform PeerWrite PeerLocalPath
  ScheduledCopyPath ObservationGranted NativeEffects applyPeer fetchGranules)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Copy.RISCV64 (Placement publicTrace)
open Discv5.Random.RISCV64 (CopyRegionGrant)
open Discv5.MessageDecrypt.RISCV64 (CopyResult)
open Crypto.ARM64.Imported (caller_region_read)
open EthLibPacket.Networking.Discv5 (NodeId)

set_option maxRecDepth 18000
set_option maxHeartbeats 450000

open Discv5.Reseed.RISCV64 (SamePermission)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)

variable {linked : LinkedImage} {initial s : CPU} {packet : ByteList} {node : NodeId}
  {layout : TranslatedMemory} {ordinary : Addr → Prop} {start m : RegisterMachine}
  {placement : Placement}

open Crypto.AES128CTR.RISCV64 hiding constantRegion literalAddress Op
open Crypto.ChaCha20 (atByte)
open EthLibPacket.Networking.Discv5 (maskingKey)

theorem Live.ctr (entry : Entry linked initial packet node)
    (live : Live linked initial packet s) :
    CtrCodeLoaded (ctrAddress linked) s.mem ∧ CtrLiteralsLoaded (ctrAddress linked) s.mem ∧
    ∀ r, s.mem.canExec (ctrRegion linked r).base (ctrRegion linked r).bytes = true := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro r i fit
    have hit : (scope linked initial packet.size).shared
        (r.address (ctrAddress linked) + BitVec.ofNat 64 i) :=
      .inr (.inr (.inr (.inr (.inr (.inr (.inr (ctr_code_owned ⟨r, i, by omega, rfl⟩)))))))
    exact (congrArg UInt8.ofBitVec (live.shared _ hit)).trans (entry.ctrImage.bytes r i fit)
  · intro r i fit
    simp only [← live.rights _]
    exact entry.ctrImage.readOnly r i fit
  · intro i
    have hit : (constantRegion linked).Contains
        (Crypto.AES128CTR.RISCV64.literalAddress (ctrAddress linked) i) := by
      simpa [constantRegion, Crypto.AES128CTR.RISCV64.constantRegion,
        Crypto.AES128CTR.RISCV64.literalAddress] using
        (caller_region_contains_offset (constantRegion linked) entry.constAccess.valid i.val i.isLt)
    exact (live.shared _ (.inr (.inr (.inr (.inl hit))))).trans (entry.ctrLiterals.bytes i)
  · intro i
    rw [← live.rights]
    exact entry.ctrLiterals.immutable i
  · intro r
    exact (sameExec live.rights _ _).trans (entry.ctrExec r)

theorem Live.key (entry : Entry linked initial packet node)
    (live : Live linked initial packet s) (j : Fin 16) :
    s.mem.read8 (atByte (initial.reg 11) j.val) = (maskingKey node)[j].toBitVec := by
  let k : Fin 32 := ⟨j.val, by omega⟩
  have hit := caller_region_contains_offset (nodeIdBuffer initial) entry.nodeIdAccess.valid k.val k.isLt
  change s.mem.read8 (atByte (initial.reg 11) j.val) = ((maskingKey node)[j.val]'j.isLt).toBitVec
  rw [maskingKey, Vector.getElem_ofFn]
  exact (live.shared _ (.inr (.inl hit))).trans (entry.nodeIdEncoding k)

end Discv5.PacketDecode.RISCV64
