import Proofs.Discv5ShellOpenRISCV64LinuxEndpointCall

namespace Discv5.ShellOpen.RISCV64.Linux

open Discv5.ShellOpen.Linux
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellReceive.RISCV64.Linux (Placement memoryView inRegions readGPR accesses operands
  RAM complete storePartial endpointPlacement EndpointObservation executeScalar prepare retire GPR Registers update agrees)
open Discv5.ShellReceive.RISCV64.Linux (Local StoreWidth ordinaryInstruction ArithmeticReady
  agreesNext agreesPC agreesWrite)

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine Site granulesAt)
open Discv5.ShellNow.LinuxRISCV64 (pc sp link)
open Discv5.ENREndpoint.RISCV64 (writeRAM)

variable {ep : UDPEndpoint} {c : Exchange} {place : Placement} {s : Machine}
  {rf : Registers} {state after : RunState} {slot : Slot} {v : Surface}
  {log : List Receipt} {bound : Nat}


open Discv5.ShellEndpoint (Sockaddr)
open Discv5.ShellEndpoint.LinuxRISCV64 (fields)

/-- Successful getsockname defines each field of the native family it returns.
Padding, including unused IPv6 words on IPv4, need not be initialized. -/
def NameBytes (place : Placement) (s : Machine) (c : Exchange) : Prop :=
  ∀ addr, c.replies.name = .ok addr → ∀ m : RAM,
    let a := (scratch s).address
    let len := (scratch s).length
    let view := memoryView place {s with mem := applyWrites place m a len c.writes}
    let f := fields view a
    f.family = addr.family ∧ f.portHigh = addr.portHigh ∧ f.portLow = addr.portLow ∧
    (addr.family = 2#16 → f.ipv4 = addr.ipv4 ∧ mappedBytes view len 4 = 16) ∧
    (addr.family = 10#16 → f.ipv6Low = addr.ipv6Low ∧ f.ipv6High = addr.ipv6High ∧
      mappedBytes view len 4 = 28)

theorem endpointBytes (p : AtEndpoint ep c place s rf state log bound)
    (bytes : NameBytes place s c) {addr : Sockaddr} (reply : c.replies.name = .ok addr) :
    let f := fields (memoryView place state.machine) (senderPointer s)
    f.family = addr.family ∧
    (addr.family = 10#16 → f.ipv6Low = addr.ipv6Low ∧ f.ipv6High = addr.ipv6High) ∧
    Discv5.ShellEndpoint.reference f = Discv5.ShellEndpoint.reference addr := by
  obtain ⟨m, memory⟩ := p.memory
  let a := (scratch s).address
  let view := memoryView place {s with mem := applyWrites place m a (scratch s).length c.writes}
  have same : memoryView place state.machine = view := by
    unfold view memoryView
    rw [memory]
  rw [same]
  obtain ⟨fam, hi, lo, ipv4, ipv6⟩ := bytes addr reply m
  let f := fields view a
  change f.family = addr.family at fam
  change f.portHigh = addr.portHigh at hi
  change f.portLow = addr.portLow at lo
  have four : addr.family = 2#16 → f.ipv4 = addr.ipv4 := fun h => (ipv4 h).1
  have six : addr.family = 10#16 → f.ipv6Low = addr.ipv6Low ∧ f.ipv6High = addr.ipv6High :=
    fun h => ⟨(ipv6 h).1, (ipv6 h).2.1⟩
  refine ⟨fam, six, ?_⟩
  change Discv5.ShellEndpoint.reference f = _
  have port : Discv5.ShellEndpoint.udpPort f = Discv5.ShellEndpoint.udpPort addr := by
    unfold Discv5.ShellEndpoint.udpPort
    rw [hi, lo]
  have decoded : Discv5.ShellEndpoint.decoded f = Discv5.ShellEndpoint.decoded addr := by
    unfold Discv5.ShellEndpoint.decoded
    rw [fam, port]
    split
    · rename_i h
      rw [four h]
    · split
      · rename_i h
        unfold Discv5.ShellEndpoint.ipv4Mapped
        rw [(six h).1, (six h).2]
      · rfl
  unfold Discv5.ShellEndpoint.reference
  rw [decoded, port]


end Discv5.ShellOpen.RISCV64.Linux
