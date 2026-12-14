import ImportedProofs.Discv5PacketDecode.RISCV64.AuthState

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
open EthLibPacket.Cryptography.Aes (Block)
open Discv5.MessageDecrypt.RISCV64 (restoreRights noLogicalOutsideWrite)
open Crypto.Baseline (CallAccess)
open LeanRV64D
variable {iv : Block} {t : CPU}

open EthLibPacket.Networking.Discv5 (Authdata PROTOCOL_ID mask)
variable {plain : List UInt8} {flag : UInt8} {nonce : Vector UInt8 12}

theorem record_init_keep (s : CPU) (r : Reg) (keep : r ∈ ([2,18,19,20,21,23,24] : List Reg)) :
    (recordInit s).reg r = s.reg r := by
  have other : r ≠ 0 ∧ r ≠ 6 ∧ r ≠ 17 ∧ r ≠ 22 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at keep
    rcases keep with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  obtain ⟨a,b,c,d⟩ := other
  simp only [recordInit, recordInitOps, run, List.foldl_cons, List.foldl_nil, Instruction.step,
    reg_put, reg_advance, reg_write, if_neg a, if_neg b, if_neg c, if_neg d]

theorem record_setup (entry : Entry linked initial packet node)
    (fields : Fields packet node iv plain flag nonce)
    (state : StaticReady linked initial packet iv plain flag nonce s)
    (ok : ¬ badSize packet.bytes.size flag (authSize plain))
    (len : (s.reg 24).toNat = authSize plain) (pc : s.pc = linkedAddress linked + 328#64)
    (assoc : HeaderList s.mem (initial.reg 12 + 528#64) 536 (iv.toList ++ plain.take (23 + authSize plain))) :
    let out := recordInit s
    LogicalLocalPath linked (linkedAddress linked) s recordInitSites out ∧
    AuthState linked initial packet iv flag nonce (authBytes plain) (associatedBytes iv plain) out ∧
    RecordDescriptor initial out 0 ∧ out.pc = linkedAddress linked + 352#64 := by
  obtain ⟨path, arrived⟩ := record_init_executed pc (state.live.loaded entry)
    ((sameExec state.live.rights _ _).trans entry.wrapperExec)
    (by rw [state.live.header]; exact header_write_word entry state.live.rights 216 (by decide) (by decide))
    (by rw [state.live.header]; exact header_write_word entry state.live.rights 200 (by decide) (by decide))
    (by rw [state.live.header]; exact header_write_word entry state.live.rights 208 (by decide) (by decide))
  obtain ⟨ptr, mem⟩ := record_init_shape s
  have keep := record_init_keep s
  dsimp only
  generalize recordInit s = q at path arrived ptr mem keep ⊢
  have writes := record_writes state.live.header mem
  have live := writes.live entry state.live (by decide) path.permissions path.read_carry
    (keep 2 (by decide)) (keep 18 (by decide)) (keep 19 (by decide)) (keep 20 (by decide)) (keep 21 (by decide))
  obtain ⟨fit, bound⟩ := fields.accepted ok
  have assocSize : (associatedBytes iv plain).length ≤ 512 := by
    rw [associatedBytes, associated_size iv plain _ fit]; omega
  have dataSize : (authBytes plain).length = authSize plain := by
    rw [authBytes, List.length_take, List.length_drop]; omega
  obtain ⟨vector, data, value⟩ := writes.header_fixed (by decide) (by decide)
    state.vector state.nonceBytes state.flagValue
  rw [state.clear] at ptr
  refine ⟨path, ⟨live, ptr, (keep 23 (by decide)).trans state.kind,
    (congrArg BitVec.toNat (keep 24 (by decide))).trans (len.trans dataSize.symm), ?_,
    vector, data, value, writes.list (by decide) 528 ?_ (.inr (by decide)) assoc,
    dataSize.le.trans bound, assocSize⟩, ?_, arrived⟩
  · exact bytes_slice (s := q) (writes.clear entry (by decide) fields.range.2 state.plainBytes) 23 _
  · change 528 + 24 + (associatedBytes iv plain).length ≤ 1064
    omega
  · have desc := record_descriptor s
    rw [← mem, state.live.header] at desc
    exact desc

end Discv5.PacketDecode.RISCV64
