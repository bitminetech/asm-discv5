import ImportedProofs.Discv5PacketDecode.RISCV64.WrapperSafety
import ImportedProofs.Discv5PacketDecode.RISCV64.FixedRegisters
import ImportedProofs.Discv5PacketDecode.RISCV64.SequenceResult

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


/-- Each callee segment includes its incoming JAL. The fixed base selects the
linked image, and the public arguments index the full callee observations. -/
inductive Observation where
  | wrapper (body : List Site) (accesses : List Access)
  | copy (offset : Nat) (src dst : Addr) (count : Nat)
  | cipher (accesses : List (List Access))
  | load (src : Addr)

def Observation.cost : Observation → Nat
  | .wrapper body _ => body.length
  | .copy _ _ _ n => 1 + (7 * n + 2)
  | .cipher groups => 1 + groups.length
  | .load _ => 1 + 60

def cost (trace : List Observation) := (trace.map Observation.cost).sum

theorem cost_append (left right : List Observation) :
    cost (left ++ right) = cost left + cost right := by simp [cost]

structure Cursor (layout : TranslatedMemory) (ordinary : Addr → Prop)
    (start m : RegisterMachine) (s : CPU) : Prop where
  view : VirtualState layout m s
  system : SystemRegistersAgree start m
  physical : RAMFrame ordinary start m

def Edge (layout : TranslatedMemory) (ordinary : Addr → Prop) (linked : LinkedImage)
    (offset : Nat) (s : CPU) (m ready : RegisterMachine) (peer : Option (PeerWrite layout ordinary)) :=
  ∃ site, siteAt linked offset = some site ∧ s.pc = callPC linked offset ∧
    PeerLocalPath layout ordinary m [peer] [site.instr] ready ∧
    (∀ a ∈ fetchGranules s.pc 4, ObservationGranted layout (applyPeer m peer) s 4 a) ∧
    NativeEffects (applyPeer m peer) ready

inductive Evidence (plan : Timeline layout ordinary) (linked : LinkedImage) (initial : CPU)
    (packet : ByteList) (tick : Nat) (m : RegisterMachine) (s : CPU) :
    Observation → RegisterMachine → CPU → Prop where
  | wrapper {sites final t}
      (logical : LogicalLocalPath linked (linkedAddress linked) s sites t)
      (ran : ScheduledLocal layout ordinary linked (linkedAddress linked) m (ticks plan tick sites.length)
        sites (wrapperObservations s sites) final) :
      Evidence plan linked initial packet tick m s (.wrapper sites (wrapperObservations s sites)) final t
  | copy {offset src dst n ready final t}
      (atCopy : offset ∈ copySites) (space : CopySpace linked initial packet src dst n)
      (args : s.reg 11 = src ∧ s.reg 10 = dst ∧ (s.reg 12).toNat = n)
      (edge : Edge layout ordinary linked offset s m ready (plan tick))
      (ran : ScheduledCopyPath layout ordinary (copyAddress linked) ready (ticks plan (tick+1) (7*n+2))
        (publicTrace (copyAddress linked) n dst src) final)
      (audit : CopyAudit layout ordinary linked (enteredState linked offset s) ready final
        (ticks plan (tick+1) (7*n+2)))
      (result : CopyResult (copyProfile linked) layout ordinary (enteredState linked offset s) t ready final) :
      Evidence plan linked initial packet tick m s (.copy offset src dst n) final t
  | cipher {ready final out ops}
      (regs : CtrRegisters initial (ctrEntered linked s))
      (edge : Edge layout ordinary linked ctrSite s m ready (plan tick))
      (ran : Discv5.SendWhoareyou.RISCV64.ObservedPath layout ordinary (maskModel linked s)
        ready (ticks plan (tick+1) (maskEvents linked s).length) ops final (maskEvents linked s))
      (call : CtrScheduledRun (ctrAddress linked) (noLogicalOutsideWrite (scope linked initial packet.size).protected)
        (tick+1) (maskModel linked s) (maskEvents linked s) out)
      (access : ∀ group ∈ maskEvents linked s, ∀ a ∈ group,
        CallAccess (ctrLoan linked (ctrEntered linked s)) (memoryEvent a)) :
      Evidence plan linked initial packet tick m s (.cipher (maskEvents linked s)) final
        (restoreRights (ctrEntered linked s) out)
  | load {ready final}
      (args : s.reg 10 = authBase initial + 16#64 ∧ s.reg 11 = 8#64)
      (edge : Edge layout ordinary linked loadBESite s m ready (plan tick))
      (ran : LoadBEObservedPath layout ordinary (loadBEAddress linked) ready (ticks plan (tick+1) 60)
        loadBEPlan (Discv5.LoadBE.RISCV64.callTrace (loadBEAddress linked) (s.reg 10) 8) final)
      (grant : ∀ event ∈ Discv5.LoadBE.RISCV64.callTrace (loadBEAddress linked) (s.reg 10) 8,
        Discv5.LoadBE.RISCV64.Granted (Discv5.Reseed.RISCV64.readView s.mem layout.observed layout.observed)
          (loadBEAddress linked) ready 8 event) :
      Evidence plan linked initial packet tick m s (.load (s.reg 10)) final
        (loadBEEnding (loadBEEntered linked s) loadBEPlan)

structure Recorded (plan : Timeline layout ordinary) (linked : LinkedImage) (initial : CPU)
    (packet : ByteList) (tick : Nat) (m : RegisterMachine) (s : CPU) (event : Observation)
    (final : RegisterMachine) (out : CPU) : Prop where
  before : VirtualState layout m s
  after : VirtualState layout final out
  fixed : Fixed s out
  evidence : Evidence plan linked initial packet tick m s event final out
  native : ∃ code, Segment plan (initial.reg 1) tick m code final ∧ code.length = event.cost

inductive Run (plan : Timeline layout ordinary) (linked : LinkedImage) (initial : CPU) (packet : ByteList) :
    Nat → RegisterMachine → CPU → List Observation → Nat → RegisterMachine → CPU → Prop where
  | single {tick m s event final out} (step : Recorded plan linked initial packet tick m s event final out) :
    Run plan linked initial packet tick m s [event] (tick + event.cost) final out
  | join {tick m s front next mid t tail finish last u}
      (left : Run plan linked initial packet tick m s front next mid t)
      (right : Run plan linked initial packet next mid t tail finish last u) :
    Run plan linked initial packet tick m s (front ++ tail) finish last u

end Discv5.PacketDecode.RISCV64
