import ImportedProofs.Discv5PacketEncode.RISCV64AfterSeal
import ImportedProofs.Discv5PacketEncode.RISCV64CipherParent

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

open Crypto.RISCV64.SailPort (SystemRegistersAgree)
variable {t : Machine}

theorem BodyHost.after_cipher (host : BodyHost linked p base stop l f i text s)
    (system : SystemRegistersAgree s t) (ram : RAMFrame p.ordinary s t)
    (frame : BodyFrame l f text (ramView p s) (ramView p t)) :
    BodyHost linked p base stop l f i text t := by
  have same (u : Machine)
      (code : ∀ q, text q → (view p u).byteAt q = (view p t).byteAt q) :
      ∀ q, text q → (view p u).byteAt q = (view p s).byteAt q :=
    fun q hit => (code q hit).trans (frame.shared _ (.inl hit))
  exact ⟨⟨fun u sys mem code => host.words.host u (system.trans sys) (ram.trans mem)
      (same u code),host.words.contiguous,
      fun u sys mem => host.words.ordinary u (system.trans sys) (ram.trans mem)⟩,
    fun u sys mem code => host.copies u (system.trans sys) (ram.trans mem) (same u code)⟩

end Discv5.PacketEncode.RISCV64
