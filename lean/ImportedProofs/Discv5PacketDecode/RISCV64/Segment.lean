import ImportedProofs.Discv5PacketDecode.RISCV64.Timeline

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
open Crypto.Baseline (CallAccess)
open LeanRV64D
variable {iv : Block} {t : CPU}

open Discv5.ChallengeNew.RISCV64 (NativePrefix ScopedPrefix peer_native_effects history_footprint)

variable {plan : Timeline layout ordinary} {tick : Nat} {stop : Addr}
  {last final : RegisterMachine} {peer : Option (PeerWrite layout ordinary)}
  {peers : List (Option (PeerWrite layout ordinary))} {ops : List instruction} {sites' : List Site}

structure ReturnLink (linked : LinkedImage) (stop : Addr) : Prop where
  wrapper : ∀ site ∈ sites linked, linkedAddress linked + BitVec.ofNat 64 site.offset ≠ stop
  copy : ∀ site ∈ Discv5.Copy.RISCV64.sites, copyAddress linked + BitVec.ofNat 64 site.offset ≠ stop
  load : ∀ i, loadBEAddress linked + BitVec.ofNat 64 (loadBESitePlan i).offset ≠ stop
  ctr : ∀ r, ¬ (ctrRegion linked r).Contains stop

theorem active_pc (view : VirtualState layout (applyPeer m peer) s) (apart : s.pc ≠ stop) :
    m.regs.get? .PC ≠ some stop := by
  intro h
  have eq : (applyPeer m peer).regs.get? .PC = some stop := by cases peer <;> exact h
  exact apart (Option.some.inj (view.regs.pc.symm.trans eq))

structure Segment (plan : Timeline layout ordinary) (stop : Addr) (tick : Nat)
    (m : RegisterMachine) (code : List instruction) (final : RegisterMachine) : Prop where
  steps : ExecutionAt plan stop tick m code final
  effects : NativeEffects m final

theorem Segment.append {more : List instruction} (a : Segment plan stop tick m ops last)
    (b : Segment plan stop (tick + ops.length) last more final) :
    Segment plan stop tick m (ops ++ more) final :=
  ⟨a.steps.append b.steps, a.effects.trans b.effects⟩

theorem scheduled_prefix {obs : List Access} (back : ReturnLink linked stop)
    (run : ScheduledLocal layout ordinary linked (linkedAddress linked) m peers sites' obs final) :
    ScopedPrefix layout ordinary stop m peers (sites'.map (·.instr)) final ∧ NativeEffects m final := by
  induction run with
  | nil m => exact ⟨.done _, .refl _⟩
  | cons view loc _ _ _ retired frame effects _ ih =>
    have active := active_pc view (loc.atPC.symm ▸ back.wrapper _ loc.member)
    exact ⟨.retire active retired frame ih.1, ((peer_native_effects _ _).trans effects).trans ih.2⟩

theorem scheduled_segment {obs : List Access} (back : ReturnLink linked stop)
    (run : ScheduledLocal layout ordinary linked (linkedAddress linked) m (ticks plan tick sites'.length)
      sites' obs final) : Segment plan stop tick m (sites'.map (·.instr)) final := by
  obtain ⟨path, effects⟩ := scheduled_prefix back run
  refine ⟨?_, effects⟩
  unfold ExecutionAt
  rw [List.length_map]
  exact path

end Discv5.PacketDecode.RISCV64
