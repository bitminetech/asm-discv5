import ImportedProofs.Discv5PacketDecode.RISCV64.HandshakeReference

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
variable {r : Reg}

def GuardKeeps (s t : CPU) : Prop :=
  ∀ r ∈ ([2,18,19,20,21,22,23,24] : List Reg), t.reg r = s.reg r

private theorem guard_reg (h : r ∈ ([2,18,19,20,21,22,23,24] : List Reg)) :
    r ≠ 0 ∧ r ≠ 5 ∧ r ≠ 17 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem branch_reg (s : CPU) (kind : Branch) (a b : Reg) (offset : Addr) (width : Nat) :
    ((⟨.branch kind a b offset, width⟩ : Instruction).step s).reg r = s.reg r := by
  simp only [Instruction.step]
  split <;> rfl

theorem minimum_keep (s : CPU) : GuardKeeps s (minimumHandshake s) := by
  intro r h
  obtain ⟨z, _, b⟩ := guard_reg h
  simp only [minimumHandshake, run, List.foldl_cons, List.foldl_nil, branch_reg]
  simp only [Instruction.step, reg_put, reg_advance, if_neg z, if_neg b]

theorem check_size_keep (kind : HandshakeSize) (s : CPU) : GuardKeeps s (checkHandshakeSize kind s) := by
  intro r h
  obtain ⟨z, a, b⟩ := guard_reg h
  simp only [checkHandshakeSize, HandshakeSize.fetch, HandshakeSize.setExpected,
    HandshakeSize.branch, run, List.foldl_cons, List.foldl_nil, branch_reg]
  simp only [Instruction.step, reg_put, reg_advance, if_neg z, if_neg a, if_neg b]

theorem record_limit_keep (s : CPU) : GuardKeeps s (recordLimit s) := by
  intro r h
  obtain ⟨z, a, b⟩ := guard_reg h
  simp only [recordLimit, recordLimitBranch, recordLimitOps, run, List.foldl_cons, List.foldl_nil, branch_reg]
  simp only [Instruction.step, reg_put, reg_advance, if_neg z, if_neg a, if_neg b]

end Discv5.PacketDecode.RISCV64
