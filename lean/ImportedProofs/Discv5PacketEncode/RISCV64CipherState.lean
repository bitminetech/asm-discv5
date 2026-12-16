import ImportedProofs.Discv5PacketEncode.RISCV64PostHost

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
open Discv5.Reseed.RISCV64 (Populated VirtualState present_of_view)

/-- The information about the loaded program and platform needed at
    another native call. No payload or output value is constrained. -/
structure CipherState (p : Placement) (text : Address → Prop)
    (initial current : Machine) : Prop where
  bytes : ∀ q, text q → (view p current).byteAt q = (view p initial).byteAt q
  system : SystemRegistersAgree initial current
  ram : RAMFrame p.ordinary initial current
  live : Populated current

variable {t u : Machine}

theorem CipherState.start (s : Machine) (live : Populated s) :
    CipherState p text s s :=
  ⟨fun _ _ => rfl,fun _ _ => rfl,.refl _ _,live⟩

theorem CipherState.advance (first : CipherState p text s t)
    (ambient : Ambient p t u)
    (frame : ReturnFrame l f text (ramView p t) (ramView p u)) :
    CipherState p text s u :=
  ⟨fun q hit => Eq.trans (frame.shared q (.inl hit)) (first.bytes q hit),
    first.system.trans ambient.system,first.ram.trans ambient.ram,ambient.live first.live⟩

theorem CipherState.call (first : CipherState p text s t) (enter : Ambient p t u)
    (unchanged : u.mem = t.mem) : CipherState p text s u := by
  refine ⟨?_,first.system.trans enter.system,first.ram.trans enter.ram,enter.live first.live⟩
  intro q hit
  refine Eq.trans ?_ (first.bytes q hit)
  change (u.mem[(p.physical q).toNat]?).getD 0 = (t.mem[(p.physical q).toNat]?).getD 0
  rw [unchanged]

theorem CipherState.after {child : Machine} {cpu : Crypto.RISCV64.CPU} {loan}
    (first : CipherState p text s child)
    (unchanged : child.mem = t.mem)
    (system : SystemRegistersAgree child u) (ram : RAMFrame p.ordinary child u)
    (virtual : VirtualState loan u cpu)
    (frame : BodyFrame l f text (ramView p t) (ramView p u)) : CipherState p text s u := by
  refine ⟨?_,first.system.trans system,first.ram.trans ram,present_of_view virtual.regs⟩
  intro q hit
  refine Eq.trans (frame.shared q (.inl hit)) (Eq.trans ?_ (first.bytes q hit))
  change (t.mem[(p.physical q).toNat]?).getD 0 = (child.mem[(p.physical q).toNat]?).getD 0
  rw [unchanged]

end Discv5.PacketEncode.RISCV64
