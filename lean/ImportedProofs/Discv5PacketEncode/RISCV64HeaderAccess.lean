import ImportedProofs.Discv5PacketEncode.RISCV64HeaderHost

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

variable {j next : HeaderPoint} {xs ys : List UInt8}

open Crypto.RISCV64.SailPort (SystemRegistersAgree)

variable {t : Machine}

/-- A Linux mapping must remain usable when the program changes ordinary
    data or general registers. Only mapped instruction and literal bytes
    are held fixed. -/
def HeaderMappingStable (linked : LinkedImage) (p : Placement) (base stop : Address)
    (l : Layout) (f : Discv5.PacketEncode.Frame) (i : Input) (text : Address → Prop)
    (s : Machine) : Prop :=
  ∀ t, SystemRegistersAgree s t → RAMFrame p.ordinary s t →
    (∀ q, text q → (view p t).byteAt q = (view p s).byteAt q) →
    HeaderHost linked p base stop l f i text t

theorem HeaderMappingStable.transport (host : HeaderMappingStable linked p base stop l f i text s)
    (ambient : Ambient p s t) (frame : BodyFrame l f text (ramView p s) (ramView p t)) :
    HeaderMappingStable linked p base stop l f i text t := by
  intro u sys ram bytes
  refine host u (ambient.system.trans sys) (ambient.ram.trans ram) ?_
  intro q hit
  exact (bytes q hit).trans (frame.shared q (.inl hit))

theorem HeaderMappingStable.current (host : HeaderMappingStable linked p base stop l f i text s) :
    HeaderHost linked p base stop l f i text s :=
  host s (fun _ _ => rfl) (.refl _ _) (fun _ _ => rfl)

end Discv5.PacketEncode.RISCV64
