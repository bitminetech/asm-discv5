import Proofs.Discv5ShellOpenRISCV64LinuxEndpointFrame
import Equal.Discv5ShellEndpointLinuxRISCV64

namespace Discv5.ShellOpen.RISCV64.Linux

open Discv5.ShellOpen.Linux
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellReceive.RISCV64.Linux (Placement memoryView inRegions readGPR accesses operands
  RAM complete storePartial endpointPlacement EndpointObservation executeScalar prepare retire GPR Registers update agrees)
open Discv5.ShellReceive.RISCV64.Linux (Local StoreWidth ordinaryInstruction ArithmeticReady
  agreesNext agreesPC agreesWrite)

open LeanRV64D LeanRV64D.Functions Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (pc link)

local notation "EndpointEntry" => Discv5.ShellEndpoint.LinuxRISCV64.Entry
local notation "EndpointPeer" => Discv5.ShellEndpoint.LinuxRISCV64.Peer
local notation "EndpointStable" => Discv5.ShellEndpoint.LinuxRISCV64.Stable
local notation "EndpointCode" => Discv5.ShellEndpoint.LinuxRISCV64.code
local notation "EndpointInput" => Discv5.ShellEndpoint.LinuxRISCV64.input
local notation "EndpointOutput" => Discv5.ShellEndpoint.LinuxRISCV64.output
local notation "EndpointSource" => Discv5.ShellEndpoint.LinuxRISCV64.source
local notation "EndpointDestination" => Discv5.ShellEndpoint.LinuxRISCV64.destination
local notation "EndpointCompleted" => Discv5.ShellEndpoint.LinuxRISCV64.Completed
local notation "EndpointReplay" => Discv5.ShellEndpoint.LinuxRISCV64.Replay
local notation "EndpointOwned" => Discv5.ShellEndpoint.LinuxRISCV64.Owned
local notation "endpointImageBytes" => Discv5.ShellEndpoint.LinuxRISCV64.imageBytes

theorem endpointPeerLoan {place : Placement} {initial s : Machine} {a : Address}
    (peer : Peer place initial a) (start : pc s = endpointBase (pc initial))
    (checked : EndpointEntry (endpointPlacement place s) s)
    (read : readLoan place initial (readGPR s (r 10)) 24)
    (write : writeLoan place initial (readGPR s (r 11)) 32) :
    EndpointPeer (endpointPlacement place s) s a := by
  obtain ⟨src, dst⟩ := endpointArgRegs checked
  rw [src] at read
  rw [dst] at write
  refine ⟨peer.1, ?_, ?_⟩
  · intro v leased
    rcases leased with inside | inside
    · change (EndpointCode (pc s)).Contains v at inside
      rw [start] at inside
      exact peer.2.2 v (endpointStableCode inside)
    · obtain ⟨i, hi, address⟩ := region_offset_exists checked.inputExtent inside
      exact address ▸ peerReadAway peer (read i hi).1
  · rintro ⟨v, inside, alias⟩
    obtain ⟨i, hi, address⟩ := region_offset_exists checked.outputExtent inside
    exact peer.2.1 ⟨v, address ▸ (write i hi).1, alias⟩

private theorem endpointPatchedEntry {place : Placement} {s : Machine} {a : Address}
    (entry : EndpointEntry (endpointPlacement place s) s)
    (peer : EndpointPeer (endpointPlacement place s) s a) (b : BitVec 8) :
    EndpointEntry (endpointPlacement place (patch s a b)) (patch s a b) := by
  have stable (t : Machine)
      (updated : EndpointStable (endpointPlacement place (patch s a b)) (pc s) (EndpointSource s) (patch s a b) t) :
      EndpointStable (endpointPlacement place s) (pc s) (EndpointSource s) s t := by
    refine ⟨⟨updated.1.registers, updated.1.tags, updated.1.output, updated.1.counter, updated.1.choice⟩,
      (MetadataFrame.insert peer.1 b).trans updated.2.1, ?_⟩
    intro p leased
    exact (updated.2.2 p leased).trans (patchMemory (peer.2.1 p leased))
  have codeExtent : (EndpointCode (pc s)).Valid := entry.width
  refine {entry with
    image := ?_
    boundary := {entry.boundary with
      profile := fun t ok => entry.boundary.profile t (stable t ok)
      fetchRAM := ?_
      dataRAM := ?_
      storeRAM := fun t ok p w sizes align grant => entry.boundary.storeRAM t (stable t ok) p w sizes align grant
      unmasked := fun t ok p inside => entry.boundary.unmasked t (stable t ok) p inside
      dataProfile := fun t ok => entry.boundary.dataProfile t (stable t ok) }}
  · intro t ok p w sizes grant
    have before := entry.boundary.fetchRAM t (stable t ok) p w sizes grant
    have bytes : mappedBytes (memoryView place (patch s a b)) p w = mappedBytes (memoryView place s) p w :=
      mappedChildren (fun i hi => patchMemory (peer.2.1 _ (.inl (grant i hi))))
    exact ⟨before.1, bytes ▸ before.2⟩
  · intro t ok p w sizes align grant
    have before := entry.boundary.dataRAM t (stable t ok) p w sizes align grant
    have bytes : mappedBytes (memoryView place (patch s a b)) p w = mappedBytes (memoryView place s) p w :=
      mappedChildren (fun i hi => patchMemory (peer.2.1 _ (.inr (grant i hi))))
    exact ⟨before.1, bytes ▸ before.2⟩
  · intro i hi
    have fits : i < (EndpointCode (pc s)).size := Nat.lt_of_lt_of_le hi
      (show Discv5.ShellEndpoint.LinuxRISCV64.imageBytes.length ≤ 140 from by decide +kernel)
    have bound := offset_in_region codeExtent fits
    have apart := peer.2.1 _ (.inl bound)
    change (patch s a b).mem[(place.backing (pc s + BitVec.ofNat 64 i)).toNat]?.getD 0 = _
    rw [patchMemory (show place.backing (pc s + BitVec.ofNat 64 i) ≠ a from apart)]
    exact entry.image i hi

theorem endpointPatch {place : Placement} {initial s t : Machine} {a : Address} {c : Exchange}
    {events : List Discv5.ShellEndpoint.LinuxRISCV64.Observation}
    (peer : Peer place initial a) (b : BitVec 8) (start : pc s = endpointBase (pc initial))
    (live : pc s ≠ link initial) (ra : link s = pc initial + 224)
    (entry : EndpointEntry (endpointPlacement place s) s)
    (read : readLoan place initial (readGPR s (r 10)) 24)
    (write : writeLoan place initial (readGPR s (r 11)) 32)
    (done : EndpointCompleted s t events) :
    Replay place c (patch initial a b) (patch s a b) (events.map .endpoint) [] (patch t a b) := by
  have granted := endpointPeerLoan peer start entry read write
  have frame := RISCV64.Linux.discv5_shell_endpoint.equal.concurrency _ s t events entry done a b granted
  have checked := endpointPatchedEntry entry granted b
  have completed : EndpointCompleted (patch s a b) (patch t a b) events :=
    ⟨frame s [] events (.done s) done.1 rfl, done.2⟩
  have src : readLoan place (patch initial a b) (readGPR (patch s a b) (r 10)) 24 := by
    rw [readGPRPatch]
    exact read
  have dst : writeLoan place (patch initial a b) (readGPR (patch s a b) (r 11)) 32 := by
    rw [readGPRPatch]
    exact write
  have step := Replay.endpoint (owner := patch initial a b) (s := patch s a b) (c := c)
    _ rfl start live ra checked src dst completed (.done _)
  rwa [List.append_nil] at step


end Discv5.ShellOpen.RISCV64.Linux
