import ImportedProofs.Discv5PacketDecode.RISCV64.AuthLength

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

theorem flag_word_one (flag : UInt8) : flag.toBitVec.zeroExtend 64 = 1#64 ↔ flag = 1 := by
  constructor
  · intro same
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_toNat_eq
    have eq := congrArg BitVec.toNat same
    change (flag.toBitVec.setWidth 64).toNat = (1#64).toNat at eq
    rw [BitVec.toNat_setWidth_of_le (by decide)] at eq
    exact eq
  · rintro rfl
    rfl

theorem envelope_predicate {left n : BitVec 64}
    (size : 63 ≤ packet.bytes.size)
    (remaining : left.toNat = packet.bytes.size - 39) (len : n.toNat = authSize plain) :
    ((flag.toBitVec.zeroExtend 64 ≠ 1#64 ∧ left.toNat < 48) ∨
      left.toNat < n.toNat ∨ 473 < n.toNat) ↔ badSize packet.bytes.size flag (authSize plain) := by
  unfold badSize
  have small : left.toNat < 48 ↔ packet.bytes.size < 87 := by omega
  have short : left.toNat < n.toNat ↔ packet.bytes.size < 39 + authSize plain := by omega
  rw [small, short, len]
  simp only [ne_eq, flag_word_one]

def envelopeBody (size : Nat) (flag : UInt8) (n : Nat) :=
  envelopeSetup ++ checkSequence (flag.toBitVec.zeroExtend 64) (size - 39) n

def rejectSites := [invalidSite] ++ restoreSites ++ [returnSite]

def envelopeSites (size : Nat) (flag : UInt8) (n : Nat) :=
  let prefixSites := authSizeSites ++ envelopeBody size flag n
  if badSize size flag n then prefixSites ++ rejectSites else prefixSites

theorem envelope_stage (entry : Entry linked initial packet node)
    (fields : Fields packet node iv plain flag nonce)
    (state : StaticReady linked initial packet iv plain flag nonce s)
    (pc : s.pc = linkedAddress linked + 250#64) (len : (s.reg 24).toNat = authSize plain) :
    ∃ out, LogicalLocalPath linked (linkedAddress linked) s
      (envelopeBody packet.bytes.size flag (authSize plain)) out ∧ out.mem = s.mem ∧
      StaticReady linked initial packet iv plain flag nonce out ∧
      (out.reg 24).toNat = authSize plain ∧
      out.pc = (if badSize packet.bytes.size flag (authSize plain) then linkedAddress linked + 540#64
        else linkedAddress linked + 280#64) := by
  obtain ⟨path, next⟩ := envelope_setup_executed pc (state.live.loaded entry)
    ((sameExec state.live.rights _ _).trans entry.wrapperExec)
  obtain ⟨remaining, one, mem, stable⟩ := envelope_setup_shape s
  generalize envelopeStartState s = q at path next remaining one mem stable
  have before : StaticReady linked initial packet iv plain flag nonce q := by
    apply state.readonly mem
    intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> apply stable <;> decide
  have fit : (39#64).toNat ≤ (s.reg 21).toNat := by
    rw [state.live.length]
    exact Nat.le_trans (show 39 ≤ 63 by decide) fields.size.1
  have left : (q.reg 5).toNat = packet.bytes.size - 39 := by
    rw [remaining, BitVec.toNat_sub_of_le fit, state.live.length]
    rfl
  have n : (q.reg 24).toNat = authSize plain := by rw [stable 24 (by decide) (by decide), len]
  obtain ⟨out, run, target, unchanged, regs⟩ := envelope_branches_executed next (before.live.loaded entry)
    ((sameExec before.live.rights _ _).trans entry.wrapperExec) one
  change LogicalLocalPath linked (linkedAddress linked) q
    (checkSequence (q.reg 23) (q.reg 5).toNat (q.reg 24).toNat) out at run
  rw [left, n, before.kind] at run
  refine ⟨out, path.append run, unchanged.trans mem, before.readonly unchanged ?_, ?_, ?_⟩
  · intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> apply regs <;> decide
  · rw [regs 24 (by decide), n]
  · have kind : q.reg 23#5 = flag.toBitVec.zeroExtend 64 := before.kind
    rw [kind, if_congr (envelope_predicate (flag := flag) (left := q.reg 5#5) (n := q.reg 24#5)
      fields.size.1 left n) rfl rfl] at target
    exact target

theorem envelope_check (entry : Entry linked initial packet node)
    (fields : Fields packet node iv plain flag nonce)
    (state : StaticReady linked initial packet iv plain flag nonce s)
    (pc : s.pc = linkedAddress linked + 236#64) :
    ∃ out, LogicalLocalPath linked (linkedAddress linked) s
      (envelopeSites packet.bytes.size flag (authSize plain)) out ∧
      ((Returned initial s out 6#64 ∧ reference node packet.bytes = none ∧
        badSize packet.bytes.size flag (authSize plain)) ∨
       (StaticReady linked initial packet iv plain flag nonce out ∧
        (out.reg 24).toNat = authSize plain ∧ out.pc = linkedAddress linked + 280#64 ∧
        ¬ badSize packet.bytes.size flag (authSize plain))) := by
  obtain ⟨load, ready, next, length⟩ := read_auth_length entry fields state pc
  obtain ⟨q, body, eqBody, after, count, dest⟩ := envelope_stage entry fields ready next length
  split at dest
  next bad =>
    obtain ⟨out, endPath, result⟩ := reject_return entry after.live dest
    have eq : q.mem = s.mem := eqBody.trans (load_auth_size_shape s).2
    unfold envelopeSites
    rw [if_pos bad]
    exact ⟨out, (load.append body).append endPath,
      .inl ⟨⟨result.pc, result.stack, result.result, result.saved, result.memory.trans eq⟩,
        by rw [fields.decode, if_pos bad], bad⟩⟩
  next good =>
    unfold envelopeSites
    rw [if_neg good]
    exact ⟨q, load.append body, .inr ⟨after, count, dest, good⟩⟩

end Discv5.PacketDecode.RISCV64
