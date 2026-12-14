import ImportedProofs.Discv5PacketDecode.RISCV64.ReachCipher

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

variable {log : Script}
variable {plan : Timeline layout ordinary} {tick : Nat} {stop : Addr}
  {last final : RegisterMachine} {peer : Option (PeerWrite layout ordinary)}
  {peers : List (Option (PeerWrite layout ordinary))} {ops : List instruction} {sites' : List Site}


def Outcome (initial out : CPU) (spec : Option Header) : Prop :=
  out.pc = initial.reg 1 ∧ out.reg 2 = initial.reg 2 ∧
  (∀ r ∈ saveRegisters, out.reg r = initial.reg r) ∧
  match spec with
  | none => out.reg 10 = 6#64
  | some value => out.reg 10 = 0#64 ∧ HeaderEncoding out.mem (initial.reg 12) value

def Finished (plan : Timeline layout ordinary) (linked : LinkedImage) (initial : CPU)
    (packet : ByteList) (start : RegisterMachine) (spec : Option Header) (trace : Script) : Prop :=
  ∃ out, Reached plan linked initial packet start out trace ∧ Outcome initial out spec

variable {spec : Option Header}

theorem Reached.invalid {prev : CPU}
    (run : Reached plan linked initial packet start t log) (ret : Returned initial prev t 6#64)
    (bad : spec = none) : Finished plan linked initial packet start spec log := by
  rw [bad]
  exact ⟨t, run, ret.pc, ret.stack, ret.saved, ret.result⟩

theorem Reached.success {prev : CPU}
    (run : Reached plan linked initial packet start t log) (ok : Success initial prev t spec) :
    Finished plan linked initial packet start spec log := by
  obtain ⟨ret, value, eq, output⟩ := ok
  rw [eq]
  exact ⟨t, run, ret.pc, ret.stack, ret.saved, ret.result, output⟩

theorem Reached.reject (entry : Entry linked initial packet node)
    (env : Deployment layout ordinary placement linked initial packet start)
    (before : Reached plan linked initial packet start s log) (live : Live linked initial packet s)
    (pc : s.pc = linkedAddress linked + 540#64) (bad : spec = none) :
    Finished plan linked initial packet start spec (rejected linked (places initial) log) := by
  obtain ⟨_, path, ret⟩ := reject_return entry live pc
  exact (before.block entry env live.rights path live.atFrame checked_reject).invalid ret bad

theorem invalid_size (entry : Entry linked initial packet node)
    (env : Deployment layout ordinary placement linked initial packet start)
    (bad : ¬(63 ≤ packet.bytes.size ∧ packet.bytes.size ≤ 1280)) (plan : Timeline layout ordinary) :
    Finished plan linked initial packet start (reference node packet.bytes) (badScript linked (places initial) packet) := by
  obtain ⟨body, pc, sp, result, saved, _, invalid⟩ := invalid_length entry bad
  have cursor : Cursor layout ordinary start start initial :=
    ⟨env.view, fun _ _ => rfl, RAMFrame.refl _ _⟩
  obtain ⟨_, path, next⟩ := Run.wrapper entry env cursor (fun _ => rfl) body plan 0
  rw [invalid, badScript, wrapper_eq (phase := .entry) (loc := places initial) ⟨rfl,rfl⟩ body
    (checked_invalid _ _).1]
  exact ⟨_, ⟨_, _, path, next⟩, pc, sp, saved, result⟩

end Discv5.PacketDecode.RISCV64
