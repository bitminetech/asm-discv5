import Models.Discv5ShellSendRISCV64LinuxEntry
import Proofs.Discv5ShellSendRISCV64LinuxDecode
import Proofs.RISCV64LinkedFetch

namespace Discv5.ShellSend.RISCV64.Linux

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine Site)
open Discv5.ShellNow.LinuxRISCV64 (pc)

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

-- The compressed return occupies 2 bytes. An aligned Sail fetch uses 4
-- bytes there, while only the low half is decoded as the return instruction.
theorem siteGeometry {site : Site} (listed : site ∈ sites) : ValidSite imageBytes 132 site := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at listed
  repeat' rcases listed with rfl | listed
  all_goals first | subst site | skip
  all_goals unfold ValidSite
  all_goals decide +kernel

def NonWriteMemory (place : Placement) (initial current : Machine) : Prop :=
  ∀ p, ¬WritableByte place initial p → current.mem[p.toNat]? = initial.mem[p.toNat]?

theorem imageStable {place : Placement} {table : DescriptorTable} {socket : Socket}
    {action : Action} {initial current : Machine} (entry : Entry place table socket action initial)
    (same : NonWriteMemory place initial current) :
    ImageMapped (currentView place current) (pc initial) imageBytes := by
  intro i within
  let address := pc initial + BitVec.ofNat 64 i
  have member : code (pc initial) ∈ scratch initial ++ immutable initial action := by
    simp [immutable]
  have fits : (code (pc initial)).Valid := entry.valid _ member
  have inside : (code (pc initial)).Contains address :=
    offset_in_region fits (show i < 132 from Nat.lt_trans within (by decide : imageBytes.length < 132))
  have immutableByte : ¬WritableByte place initial (place.backing address) :=
    entry.stableAliases _ (by simp [immutable]) _ ⟨address, inside, rfl⟩
  change (current.mem[(place.backing address).toNat]?.getD 0) = _
  rw [same _ immutableByte]
  have known := entry.callerImage i within
  rw [show imageBytes[i]! = image[i]!.toBitVec by
    have bound : i < image.length := by simpa only [imageBytes, List.length_map] using within
    rw [getElem!_pos imageBytes i within, getElem!_pos image i bound]
    exact List.getElem_map UInt8.toBitVec]
  exact known

theorem fetchNativeLoaded {place : Placement} {table : DescriptorTable} {socket : Socket}
    {action : Action} {initial current : Machine} (entry : Entry place table socket action initial)
    (stable : RuntimeStable place initial current)
    (loaded : ImageMapped (currentView place current) (pc initial) imageBytes)
    {site : Site} (listed : site ∈ sites)
    (atPC : current.regs.get? .PC = some (pc initial + BitVec.ofNat 64 site.offset)) :
    (fetch ()).run current = .ok (Discv5.LoadBE.RISCV64.Encoding.fetchResult site.encoding) current ∧
    site.encoding.decode.run current = .ok site.instr current := by
  have extent := entry.valid (code (pc initial)) (by simp [immutable])
  have profile := entry.extensions current stable
  exact ⟨fetch_site extent entry.codeAlignment loaded profile.1
    (fun a w width span => (entry.fetchRAM current stable a w width
      (fun i hi => .inl (span i hi))).ordinary) (siteGeometry listed) atPC,
    decoded_with_extensions current profile.1 profile.2 listed⟩

theorem fetchNative {place : Placement} {table : DescriptorTable} {socket : Socket}
    {action : Action} {initial current : Machine} (entry : Entry place table socket action initial)
    (stable : RuntimeStable place initial current) (same : NonWriteMemory place initial current)
    {site : Site} (listed : site ∈ sites)
    (atPC : current.regs.get? .PC = some (pc initial + BitVec.ofNat 64 site.offset)) :
    (fetch ()).run current = .ok (Discv5.LoadBE.RISCV64.Encoding.fetchResult site.encoding) current ∧
    site.encoding.decode.run current = .ok site.instr current :=
  fetchNativeLoaded entry stable (imageStable entry same) listed atPC

theorem bytesViewSame (a b : LinuxMapping) (base : Address) (size : Nat)
    (same : ∀ i < size, a.byteAt (base + BitVec.ofNat 64 i) = b.byteAt (base + BitVec.ofNat 64 i)) :
    mappedBytes a base size = mappedBytes b base size := by
  match size with
  | 0 => rfl
  | 1 => simpa using same 0 (by decide)
  | n + 2 =>
    have first := same 0 (by omega)
    have rest : ∀ j < n + 1, a.byteAt (base + 1#64 + BitVec.ofNat 64 j) =
        b.byteAt (base + 1#64 + BitVec.ofNat 64 j) := by
      intro j visit
      rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      exact same (1 + j) (by omega)
    have agree := bytesViewSame a b (base + 1#64) (n + 1) rest
    simp only [mappedBytes, agree]
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      congrArg (fun x : BitVec 8 => mappedBytes b (base + 1#64) (n+1) ++ x) first

end Discv5.ShellSend.RISCV64.Linux
