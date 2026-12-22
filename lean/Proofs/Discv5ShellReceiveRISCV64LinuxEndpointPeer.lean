import Proofs.Discv5ShellReceiveRISCV64LinuxEndpointGeometry
import Equal.Discv5ShellEndpointLinuxRISCV64
import Proofs.Discv5ShellReceiveRISCV64LinuxPeer

namespace Discv5.ShellReceive.RISCV64.Linux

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

private theorem endpointClip {place : Discv5.ShellEndpoint.LinuxRISCV64.Placement}
    {base src dst stop : Address} {owner s t mid : Machine}
    {full : List Discv5.ShellEndpoint.LinuxRISCV64.Footprint}
    {before : List Discv5.ShellEndpoint.LinuxRISCV64.Observation}
    (script : Discv5.ShellEndpoint.LinuxRISCV64.Script place base src dst stop owner s full t)
    (returned : t.regs.get? .PC = some stop)
    (prefixRun : EndpointReplay base stop s before mid) :
    ∃ steps, Discv5.ShellEndpoint.LinuxRISCV64.Script place base src dst stop owner s steps mid ∧
      steps.map (Discv5.ShellEndpoint.LinuxRISCV64.observationAt base) = before := by
  induction script generalizing mid before with
  | done =>
    cases prefixRun with
    | done => exact ⟨[], .done _, rfl⟩
    | next _ _ _ inside _ _ _ _ =>
      exact (inside (by simp [Discv5.ShellEndpoint.LinuxRISCV64.pc, returned])).elim
  | next i rf stable known atPC atLink loan grant head tail ih =>
    cases prefixRun with
    | done => exact ⟨[], .done _, rfl⟩
    | next site listed current live fetched decoded retired remaining =>
      have matched := head.replay.head_from (.next site listed current live fetched decoded retired remaining)
      obtain ⟨steps, result, eq⟩ := ih returned matched.2
      exact ⟨_, .next i rf stable known atPC atLink loan grant head result,
        by rw [List.map_cons, matched.1, eq]⟩

theorem endpointPrefixPatch {place : Placement} {initial s t mid : Machine} {a : Address}
    {events before : List Discv5.ShellEndpoint.LinuxRISCV64.Observation}
    (peer : Peer place initial a) (b : BitVec 8) (start : pc s = endpointBase (pc initial))
    (entry : EndpointEntry (endpointPlacement place s) s)
    (read : readLoan place initial (readGPR s (r 10)) 24)
    (write : writeLoan place initial (readGPR s (r 11)) 32)
    (done : EndpointCompleted s t events)
    (prefixRun : EndpointReplay (pc s) (link s) s before mid) :
    EndpointReplay (pc s) (link s) (patch s a b) before (patch mid a b) := by
  have granted := endpointPeerLoan peer start entry read write
  have script := (Discv5.ShellEndpoint.LinuxRISCV64.exact_completed entry done).1.script
  obtain ⟨steps, prefixScript, eq⟩ := endpointClip script done.2 prefixRun
  exact eq ▸ prefixScript.patch_all entry a b granted

theorem endpointPatch {place : Placement} {initial s t : Machine} {a : Address}
    {events : List Discv5.ShellEndpoint.LinuxRISCV64.Observation}
    (peer : Peer place initial a) (b : BitVec 8) (start : pc s = endpointBase (pc initial))
    (entry : EndpointEntry (endpointPlacement place s) s)
    (read : readLoan place initial (readGPR s (r 10)) 24)
    (write : writeLoan place initial (readGPR s (r 11)) 32)
    (done : EndpointCompleted s t events) :
    EndpointEntry (endpointPlacement place (patch s a b)) (patch s a b) ∧
    EndpointCompleted (patch s a b) (patch t a b) events ∧
    ∀ mid before after, EndpointReplay (pc s) (link s) s before mid →
      EndpointReplay (pc s) (link s) mid after t → events = before ++ after →
      EndpointReplay (pc s) (link s) (patch mid a b) after (patch t a b) := by
  have granted := endpointPeerLoan peer start entry read write
  have frame := RISCV64.Linux.discv5_shell_endpoint.equal.concurrency _ s t events entry done a b granted
  exact ⟨endpointPatchedEntry entry granted b, ⟨frame s [] events (.done s) done.1 rfl, done.2⟩, frame⟩

end Discv5.ShellReceive.RISCV64.Linux
