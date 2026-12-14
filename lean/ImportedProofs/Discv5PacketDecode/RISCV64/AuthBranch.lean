import ImportedProofs.Discv5PacketDecode.RISCV64.RecordSetup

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
variable {iv' : Block} {flag : UInt8} {nonce : Vector UInt8 12} {data assoc : List UInt8}
  {count : Nat}

def authTarget (flag : UInt8) (n : Nat) :=
  if flag = 0 then if n = 32 then 364 else 540
  else if flag = 1 then if n = 24 then 392 else 540
  else if flag = 2 then 426 else 540

theorem flag_iff (a b : UInt8) :
    a.toBitVec.zeroExtend 64 = b.toBitVec.zeroExtend 64 ↔ a = b := by
  constructor
  · intro h
    have eq := congrArg BitVec.toNat h
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth_of_le (show 8 ≤ 64 by decide)] at eq
    exact UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq eq)
  · rintro rfl; rfl

theorem dispatch_target (state : AuthState linked initial packet iv flag nonce data assoc s) :
    dispatchTarget (s.reg 23#5) (s.reg 24#5) = authTarget flag data.length := by
  have flagValue : s.reg 23#5 = flag.toBitVec.zeroExtend 64 := state.kind
  have size : (s.reg 24#5).toNat = data.length := state.len
  have msg : s.reg 24#5 = 32#64 ↔ data.length = 32 := by rw [← BitVec.toNat_inj, size]; rfl
  have who : s.reg 24#5 = 24#64 ↔ data.length = 24 := by rw [← BitVec.toNat_inj, size]; rfl
  have zero : s.reg 23#5 = 0#64 ↔ flag = 0 := by rw [flagValue]; exact flag_iff flag 0
  have one : s.reg 23#5 = 1#64 ↔ flag = 1 := by rw [flagValue]; exact flag_iff flag 1
  have two : s.reg 23#5 = 2#64 ↔ flag = 2 := by rw [flagValue]; exact flag_iff flag 2
  simp only [dispatchTarget, authTarget, zero, one, two, msg, who]

theorem bad_target (bad : authTarget flag data.length = 540) : v4Auth flag data = none := by
  by_cases msg : flag = 0
  · subst flag
    have short : data.length ≠ 32 := by intro h; simp [authTarget, h] at bad
    rw [v4_message, vectorOf_none short]; rfl
  by_cases who : flag = 1
  · subst flag
    have short : data.length ≠ 24 := by intro h; simp [authTarget, h] at bad
    rw [v4_challenge, if_neg short]
  have other : flag ≠ 2 := by intro h; simp [authTarget, h] at bad
  exact v4_unknown flag data ⟨msg, who, other⟩

theorem auth_branch (entry : Entry linked initial packet node)
    (state : AuthState linked initial packet iv flag nonce data assoc s)
    (desc : RecordDescriptor initial s 0)
    (pc : s.pc = linkedAddress linked + 352#64) :
    ∃ out, LogicalLocalPath linked (linkedAddress linked) s (dispatchSites linked (dispatchSteps (flag.toBitVec.zeroExtend 64))) out ∧
      AuthState linked initial packet iv flag nonce data assoc out ∧ RecordDescriptor initial out 0 ∧
      out.pc = linkedAddress linked + BitVec.ofNat 64 (authTarget flag data.length) := by
  obtain ⟨out, path, pos, mem, keep⟩ := auth_dispatch_executed pc (state.live.loaded entry)
    ((sameExec state.live.rights _ _).trans entry.wrapperExec)
  rw [dispatch_target state] at pos
  rw [← state.kind]
  refine ⟨out, path, state.readonly mem ?_, ?_, pos⟩
  · intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> apply keep <;> decide
  · unfold RecordDescriptor
    rw [mem]
    exact desc

end Discv5.PacketDecode.RISCV64
