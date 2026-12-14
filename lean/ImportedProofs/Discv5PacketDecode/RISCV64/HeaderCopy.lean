import ImportedProofs.Discv5PacketDecode.RISCV64.Fields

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

variable {offset lo : Nat} {ready final : RegisterMachine} {src : Addr} {data : List UInt8}

structure HeaderArgs (linked : LinkedImage) (initial s : CPU) (offset lo : Nat)
    (src : Addr) (data : List UInt8) : Prop where
  pc : s.pc = callPC linked offset
  dst : s.reg 10 = initial.reg 12 + BitVec.ofNat 64 lo
  source : s.reg 11 = src
  count : (s.reg 12).toNat = data.length
  bytes : Bytes s.mem src data
  fit : lo + data.length ≤ 1064

structure HeaderCopied (linked : LinkedImage) (initial : CPU) (packet : ByteList)
    (s t : CPU) (offset lo : Nat) (data : List UInt8) : Prop where
  live : Live linked initial packet t
  writes : HeaderWrites initial s t lo (lo + data.length)
  returned : t.pc = resumePC linked offset
  copied : Bytes t.mem (initial.reg 12 + BitVec.ofNat 64 lo) data
  keep : ∀ r ∈ ([22,23,24,25,26,27] : List Reg), t.reg r = s.reg r

theorem HeaderArgs.copied (entry : Entry linked initial packet node)
    (live : Live linked initial packet s)
    (args : HeaderArgs linked initial s offset lo src data)
    (result : CopyResult (copyProfile linked) layout ordinary
      (enteredState linked offset s) t ready final)
    (raw : ∀ a, t.mem.rawPerm a = s.mem.rawPerm a) (pc : t.pc = resumePC linked offset) :
    HeaderCopied linked initial packet s t offset lo data := by
  have writes := header_copy args.dst result
  rw [args.count] at writes
  have reads := raw_perm_read_carry raw (fun a => (result.permission a).symm)
  refine ⟨writes.live entry live args.fit result.permission reads ?_ ?_ ?_ ?_ ?_, writes, pc, ?_, ?_⟩
  · exact CopyResult.preserved_register result _ (by decide) (by decide)
  · exact CopyResult.preserved_register result _ (by decide) (by decide)
  · exact CopyResult.preserved_register result _ (by decide) (by decide)
  · exact CopyResult.preserved_register result _ (by decide) (by decide)
  · exact CopyResult.preserved_register result _ (by decide) (by decide)
  · intro i hi
    have copy := result.copied i (by rw [entered_reg _ _ _ 12 (by decide), args.count]; exact hi)
    rw [entered_reg _ _ _ 10 (by decide), entered_reg _ _ _ 11 (by decide), args.dst, args.source] at copy
    exact copy.trans (args.bytes i hi)
  · intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact CopyResult.preserved_register result _ (by decide) (by decide)

theorem HeaderWrites.iv_bytes {hi : Nat} (writes : HeaderWrites initial s t lo hi)
    (low : 16 ≤ lo) (bound : hi ≤ 1064) (prev : Bytes s.mem (initial.reg 12) iv.toList) :
    Bytes t.mem (initial.reg 12) iv.toList := by
  intro i h
  have fit : i < 16 := by simpa using h
  exact (writes.byte bound (by omega) (.inl (fit.trans_le low))).trans (prev i h)

end Discv5.PacketDecode.RISCV64
