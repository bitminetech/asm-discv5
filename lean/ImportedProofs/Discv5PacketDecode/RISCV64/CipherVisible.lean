import ImportedProofs.Discv5PacketDecode.RISCV64.Visible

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

open Discv5.ChallengeNew.RISCV64 (NativePrefix ScopedPrefix peer_native_effects history_footprint)

variable {plan : Timeline layout ordinary} {tick : Nat} {stop : Addr}
  {last final : RegisterMachine} {peer : Option (PeerWrite layout ordinary)}
  {peers : List (Option (PeerWrite layout ordinary))} {ops : List instruction} {sites' : List Site}

variable {trace : List Observation} {more : List instruction} {u : CPU}

set_option maxHeartbeats 1800000

structure CipherVisible (linked : LinkedImage) (loc : Locations) (packet : ByteList) (node : NodeId)
    (s : CPU) : Prop where
  pc : s.pc = wrapperPC (ctrAddress linked) 0
  sp : s.reg 2 = loc.stack
  key : s.reg 10 = loc.id
  iv : s.reg 11 = loc.header
  input : s.reg 12 = loc.stack + 112#64
  output : s.reg 13 = loc.stack + 632#64
  desc : CtrDescriptors s (maskInputValue packet.bytes).bytes.size
  keyData : ∀ j : Fin 16, s.mem.read8 (atByte (s.reg 10#5) j.val) = (maskingKey node)[j].toBitVec
  data : ∀ i (fit : i < (maskInputValue packet.bytes).bytes.size),
    s.mem.read8 (atByte (wrapperSource s) i) = (maskInputValue packet.bytes).bytes[i].toBitVec
  access : WrapperSuccessAccess s (maskingKey node)

variable {loc : Locations}

theorem CipherVisible.public (a : CipherVisible linked loc packet node s)
    (b : CipherVisible linked loc packet node t) : WrapperPublic s t := by
  refine ⟨⟨a.pc.trans b.pc.symm, ?_⟩, a.desc.outputCapacity.trans b.desc.outputCapacity.symm,
    BitVec.eq_of_toNat_eq (a.desc.count.trans b.desc.count.symm), a.desc.offset.trans b.desc.offset.symm⟩
  intro r h
  simp only [wrapperPublicRegisters, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · rfl
  · exact a.sp.trans b.sp.symm
  · exact a.key.trans b.key.symm
  · exact a.iv.trans b.iv.symm
  · exact a.input.trans b.input.symm
  · exact a.output.trans b.output.symm

theorem CipherVisible.same (a : CipherVisible linked loc packet node s)
    (b : CipherVisible linked loc packet node t) : wrapperSuccessEvents s = wrapperSuccessEvents t :=
  wrapper_success_public_trace _ (a.public b) a.pc (ctr_base_aligned linked) (ctr_payload_room a.desc)
    _ _ _ _ a.desc.count.symm b.desc.count.symm a.keyData b.keyData a.data b.data a.access b.access

def cipherBudget : Nat := 55 + expandBudget + (79 + (344 + encrypt4Budget) * 8)

theorem CipherVisible.bound (a : CipherVisible linked loc packet node s)
    (limit : (wrapperSuccessEvents s).length ≤ 55 + expandBudget + wrapperXorBudget s) :
    (wrapperSuccessEvents s).length ≤ cipherBudget := by
  have setup := wrapper_ready_effect (ctrAddress linked) s (maskingKey node) a.pc
    (ctr_base_aligned linked) (ctr_payload_room a.desc) a.access.setup a.keyData
  have helper := ctr_xor_entry_effect _ (wrapperReady s) setup.pc a.access.helper.counter
  have count : ctrRemaining (ctrXorStart (wrapperReady s)) ≤ 496 :=
    (congrArg BitVec.toNat (helper.count.trans setup.count)).le.trans
      (a.desc.count.le.trans a.desc.payloadFits)
  unfold cipherBudget
  apply limit.trans
  unfold wrapperXorBudget ctrBatches
  exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _) _

def PossibleCipher (linked : LinkedImage) (loc : Locations) (packet : ByteList)
    (node : NodeId) (groups : List (List Access)) :=
  ∃ s, CipherVisible linked loc packet node s ∧ wrapperSuccessEvents s = groups

noncomputable def cipherGroups (linked : LinkedImage) (loc : Locations) (packet : ByteList)
    (node : NodeId) := Classical.epsilon (PossibleCipher linked loc packet node)

theorem CipherVisible.groups (a : CipherVisible linked loc packet node s) :
    cipherGroups linked loc packet node = wrapperSuccessEvents s := by
  have proof : ∃ groups, PossibleCipher linked loc packet node groups := ⟨_, s, a, rfl⟩
  obtain ⟨_, b, eq⟩ := Classical.epsilon_spec proof
  exact eq.symm.trans (b.same a)

end Discv5.PacketDecode.RISCV64
