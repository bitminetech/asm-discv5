import ImportedProofs.Discv5PacketDecode.RISCV64.AddressFlow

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

structure Locations where
  sp : Addr
  input : Addr
  id : Addr
  header : Addr

def places (s : CPU) : Locations := ⟨s.reg 2, s.reg 10, s.reg 11, s.reg 12⟩

def Locations.stack (loc : Locations) := loc.sp - 1152#64
def Locations.clear (loc : Locations) := loc.stack + 656#64
def Locations.auth (loc : Locations) := loc.clear + 23#64

inductive Stage where
  | entry | frame | clear | auth

def Stage.known : Stage → Known
  | .entry => fun r => r == 0 || r == 2 || r == 10
  | .frame => fun r => r == 0 || r == 2 || r == 19
  | .clear | .auth => fun r => r == 0 || r == 2 || r == 19 || r == 22

def AtStage (loc : Locations) (s : CPU) : Stage → Prop
  | .entry => s.reg 2 = loc.sp ∧ s.reg 10 = loc.input
  | .frame => s.reg 2 = loc.stack ∧ s.reg 19 = loc.header
  | .clear => s.reg 2 = loc.stack ∧ s.reg 19 = loc.header ∧ s.reg 22 = loc.clear
  | .auth => s.reg 2 = loc.stack ∧ s.reg 19 = loc.header ∧ s.reg 22 = loc.auth

variable {loc : Locations} {phase : Stage}

theorem AtStage.agree (a : AtStage loc s phase) (b : AtStage loc t phase) :
    Matches phase.known s t := by
  intro r hit
  cases phase <;> simp only [Stage.known, Bool.or_eq_true, beq_iff_eq] at hit
  · rcases hit with (rfl | rfl) | rfl
    · rfl
    · exact a.1.trans b.1.symm
    · exact a.2.trans b.2.symm
  · rcases hit with (rfl | rfl) | rfl
    · rfl
    · exact a.1.trans b.1.symm
    · exact a.2.trans b.2.symm
  all_goals
    rcases hit with ((rfl | rfl) | rfl) | rfl
    · rfl
    · exact a.1.trans b.1.symm
    · exact a.2.1.trans b.2.1.symm
    · exact a.2.2.trans b.2.2.symm

def Possible (linked : LinkedImage) (loc : Locations) (phase : Stage) (body : List Site)
    (events : List Access) : Prop :=
  ∃ s t, AtStage loc s phase ∧ LogicalLocalPath linked (linkedAddress linked) s body t ∧
    wrapperObservations s body = events

/-- The unique address trace for a reachable public block. -/
noncomputable def wrapper (linked : LinkedImage) (loc : Locations) (phase : Stage) (body : List Site) :=
  Observation.wrapper body (Classical.epsilon (Possible linked loc phase body))

theorem wrapper_eq (atPhase : AtStage loc s phase)
    (path : LogicalLocalPath linked (linkedAddress linked) s sites' t)
    (ok : checked phase.known sites' = true) :
    wrapper linked loc phase sites' = .wrapper sites' (wrapperObservations s sites') := by
  let pred := Possible linked loc phase sites'
  have can : ∃ ev, pred ev := ⟨_, s, t, atPhase, path, rfl⟩
  obtain ⟨q, out, publicArgs, other, eq⟩ := Classical.epsilon_spec can
  exact congrArg (Observation.wrapper sites') (eq.symm.trans
    (address_flow other path (publicArgs.agree atPhase) ok))

theorem Live.atFrame (live : Live linked initial packet s) : AtStage (places initial) s .frame :=
  ⟨live.stack, live.header⟩

theorem Live.atClear (live : Live linked initial packet s) (clear : s.reg 22 = clearBase initial) :
    AtStage (places initial) s .clear := ⟨live.stack, live.header, clear⟩

theorem Live.atAuth (live : Live linked initial packet s) (auth : s.reg 22 = authBase initial) :
    AtStage (places initial) s .auth := ⟨live.stack, live.header, auth⟩

end Discv5.PacketDecode.RISCV64
