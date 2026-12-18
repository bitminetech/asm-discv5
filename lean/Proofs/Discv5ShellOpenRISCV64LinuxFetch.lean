import Requirements.Discv5ShellOpenRISCV64LinuxEntry
import Proofs.Discv5ShellOpenRISCV64LinuxDecode

namespace Discv5.ShellOpen.RISCV64.Linux

open Discv5.ShellOpen.Linux
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellReceive.RISCV64.Linux (Placement memoryView inRegions readGPR accesses operands
  RAM complete storePartial endpointPlacement EndpointObservation executeScalar prepare retire)

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine Site)
open Discv5.ShellNow.LinuxRISCV64 (pc link)

theorem stableByte {place : Placement} {ep : UDPEndpoint} {initial current : Machine}
    (entry : Entry place ep initial) (same : Frame place initial current)
    {address : Address} (inside : inRegions (stableRegions initial) address) :
    (memoryView place current).byteAt address = (memoryView place initial).byteAt address := by
  change current.mem[(place.backing address).toNat]?.getD 0 =
    initial.mem[(place.backing address).toNat]?.getD 0
  rw [same.2 _ (entry.stableAliases address inside)]

set_option maxRecDepth 4000 in
theorem imageStable {place : Placement} {ep : UDPEndpoint} {initial current : Machine}
    (entry : Entry place ep initial) (same : Frame place initial current) :
    ImageMapped (memoryView place current) (pc initial) imageBytes := by
  intro i within
  have valid : (code initial).Valid := entry.valid _ (by simp [stableRegions, executableRegions])
  have inside : (code initial).Contains (pc initial + BitVec.ofNat 64 i) :=
    offset_in_region valid (Nat.lt_trans within (by decide : imageBytes.length < executableExtent))
  rw [stableByte entry same ⟨code initial, by simp [stableRegions, executableRegions], inside⟩]
  have bound : i < image.length := by simpa only [imageBytes, List.length_map] using within
  rw [show imageBytes[i]! = image[i]!.toBitVec by
    rw [getElem!_pos imageBytes i within, getElem!_pos image i bound]
    exact List.getElem_map UInt8.toBitVec]
  exact entry.callerImage i bound

theorem currentAt_of_entry {place : Placement} {ep : UDPEndpoint} {initial current : Machine}
    (entry : Entry place ep initial) (same : Frame place initial current)
    {site : Site} (listed : site ∈ sites)
    (atPC : current.regs.get? .PC = some (pc initial + BitVec.ofNat 64 site.offset)) :
    currentAt initial current site := by
  have bound := entry.valid (code initial) (by simp [stableRegions, executableRegions])
  obtain ⟨zca, noLanding, integerM, optional, mul⟩ := entry.extensions current same.1
  have inside : (code initial).Contains (pc initial + BitVec.ofNat 64 site.offset) :=
    offset_in_region bound (by change site.offset < executableExtent; have fits := (siteGeometry listed).2.1; omega)
  have outside : pc current ≠ link initial := by
    intro samePC
    apply entry.returnOutside
    refine ⟨code initial, by simp [executableRegions], ?_⟩
    rw [← samePC]
    simpa only [pc, atPC, Option.getD_some] using inside
  refine ⟨listed, atPC, outside, ?_, decoded_with_extensions current zca noLanding listed⟩
  exact fetch_site bound entry.codeAlignment (imageStable entry same) zca
      (fun address width widths span => (entry.fetchRAM current same.1 address width widths
        (fun i hi => ⟨code initial, by simp [executableRegions], span i hi⟩)).ordinary)
      (siteGeometry listed) atPC

end Discv5.ShellOpen.RISCV64.Linux
