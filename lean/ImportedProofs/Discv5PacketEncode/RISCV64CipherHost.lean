import ImportedProofs.Discv5PacketEncode.RISCV64CipherState
import ImportedProofs.Discv5PacketEncode.RISCV64MaskLoader
import ImportedProofs.Discv5PacketEncode.RISCV64SealLoader

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view advanceData)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.Copy.RISCV64 (pointer count sourcePointer)

set_option maxHeartbeats 3400000
set_option maxRecDepth 32000

variable {linked : LinkedImage} {base stop : Address} {p : Placement} {s : Machine}

variable {l : Layout} {i : Input}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

open Crypto.RISCV64 (CPU)
open Discv5.Reseed.RISCV64 (VirtualState PeerPlatform Populated)
open Crypto.RISCV64.SailPort (SystemRegistersAgree)

/-- Immutable mappings and raw access grants. They apply independently
    of the data in the header, stack, message and output buffers. -/
structure CipherHost (linked : LinkedImage) (p : Placement) (base : Address)
    (l : Layout) (f : Discv5.PacketEncode.Frame) (text : Address → Prop)
    (origin : Machine) : Prop where
  maskText : ∀ q, maskImage (Transfer.ctr.target linked base) q → text q
  sealText : ∀ q, sealImage (Transfer.gcm.target linked base) q → text q
  live : Populated origin
  mapped : ∀ q, (callerCode base).Contains q → text q
  maskAligned : Sail.BitVec.access (Transfer.ctr.target linked base) 0 = 0#1
  sealAligned : Sail.BitVec.access (Transfer.gcm.target linked base) 0 = 0#1
  maskReturn : (sitePC linked base Transfer.ctr.resume).toNat % 2 = 0
  sealReturn : (sitePC linked base Transfer.gcm.resume).toNat % 2 = 0
  zca : ∀ t, SystemRegistersAgree origin t → (currentlyEnabled .Ext_Zca).run t = .ok true t
  image : ∀ t, CipherState p text origin t → (∃ pc, t.regs.get? .PC = some pc) →
    ∃ cpu : CPU, VirtualState (translation p (packetScope l f text).protected (packetScope l f text).exclusive) t cpu ∧
      PeerPlatform (translation p (packetScope l f text).protected (packetScope l f text).exclusive) p.ordinary t cpu ∧
      DataRights l f (fun q => cpu.mem.canRead q 1 = true) (fun q => cpu.mem.canWrite q 1 = true) ∧
      MaskLoader (Transfer.ctr.target linked base) cpu ∧ SealLoader (Transfer.gcm.target linked base) cpu
  read : ∀ t, SystemRegistersAgree origin t → RAMFrame p.ordinary origin t →
    WordRead p t (f.workingSP + 1168#64)

variable {origin : Machine}

theorem CipherHost.initial (host : CipherHost linked p base l f text origin) :
    CipherState p text origin origin :=
  .start origin host.live

end Discv5.PacketEncode.RISCV64
