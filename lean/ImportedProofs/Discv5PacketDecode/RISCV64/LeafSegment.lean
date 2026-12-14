import ImportedProofs.Discv5PacketDecode.RISCV64.Segment
import ImportedProofs.Discv5PacketDecode.RISCV64.HeaderAction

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

theorem Segment.edge {site : Site} (back : ReturnLink linked stop)
    (member : site ∈ sites linked) (pc : s.pc = linkedAddress linked + BitVec.ofNat 64 site.offset)
    (view : VirtualState layout m s)
    (run : PeerLocalPath layout ordinary m [plan tick] [site.instr] final)
    (effects : NativeEffects (applyPeer m (plan tick)) final) :
    Segment plan stop tick m [site.instr] final := by
  have active : m.regs.get? .PC ≠ some stop :=
    fun h => back.wrapper site member (pc.symm.trans (Option.some.inj (view.regs.pc.symm.trans h)))
  cases run with
  | cons step frame tail =>
    cases tail
    exact ⟨ScopedPrefix.retire active step frame (.done _), (peer_native_effects _ _).trans effects⟩

theorem Segment.copy {cost : Nat} {events : List Discv5.Copy.RISCV64.Access}
    (back : ReturnLink linked stop) (platform : PeerPlatform layout ordinary start initial)
    (system : SystemRegistersAgree start m)
    (path : ScheduledCopyPath layout ordinary (copyAddress linked) m (ticks plan tick cost) events final)
    (audit : CopyAudit layout ordinary linked s m final (ticks plan tick cost)) :
    ∃ code, Segment plan stop tick m code final ∧ code.length = cost := by
  obtain ⟨code, native⟩ := copy_schedule_is_prefix path platform.native system back.copy
  have length := native.lengths.trans (ticks_length plan tick cost)
  obtain ⟨_, _, _, _, _, frame, history, effects⟩ := audit
  refine ⟨code, ⟨?_, effects⟩, length⟩
  unfold ExecutionAt
  rw [length]
  exact ⟨native, history.symm ▸ history_footprint frame _⟩

theorem load_prefix {indices : List (Fin 10)} {trace : List Discv5.LoadBE.RISCV64.Access}
    (back : ReturnLink linked stop)
    (run : LoadBEObservedPath layout ordinary (loadBEAddress linked) m peers indices trace final) :
    ScopedPrefix layout ordinary stop m peers (indices.map fun i => (loadBESitePlan i).instr) final ∧
      NativeEffects m final := by
  induction run with
  | nil m => exact ⟨.done _, .refl _⟩
  | cons view pc retired frame effects _ ih =>
    have active := active_pc view (pc.symm ▸ back.load _)
    exact ⟨.retire active retired frame ih.1, ((peer_native_effects _ _).trans effects).trans ih.2⟩

theorem load_segment {trace : List Discv5.LoadBE.RISCV64.Access}
    (back : ReturnLink linked stop)
    (run : LoadBEObservedPath layout ordinary (loadBEAddress linked) m (ticks plan tick 60) loadBEPlan trace final) :
    Segment plan stop tick m (loadBEPlan.map fun i => (loadBESitePlan i).instr) final := by
  obtain ⟨path, effects⟩ := load_prefix back run
  refine ⟨?_, effects⟩
  unfold ExecutionAt
  rw [List.length_map, load_be_plan_count]
  exact path

end Discv5.PacketDecode.RISCV64
