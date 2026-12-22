import Models.RISCV64MetadataFrame
import Models.Discv5ShellOpenRISCV64LinuxReplay

noncomputable section

namespace Discv5.ShellOpen.RISCV64.Linux

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (pc sp link)
open Discv5.ENREndpoint.RISCV64 (OrdinaryWrite)

open Discv5.ShellOpen.Linux
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellReceive.RISCV64.Linux (Placement memoryView inRegions readGPR accesses operands
  RAM complete storePartial endpointPlacement EndpointObservation executeScalar prepare retire)

def returnCode (s : Machine) : Region := ⟨link s, 2⟩

def stableRegions (s : Machine) : List Region :=
  executableRegions s ++ [input s, returnCode s]

def WritableBacking (place : Placement) (owner : Machine) (physical : Address) : Prop :=
  ∃ address, inRegions (writableRegions owner) address ∧ place.backing address = physical

def RuntimeStable (place : Placement) (entry current : Machine) : Prop :=
  current.regs.get? .cur_privilege = entry.regs.get? .cur_privilege ∧
  current.tags = entry.tags ∧ MetadataFrame place.ordinary entry current

def Frame (place : Placement) (entry current : Machine) : Prop :=
  RuntimeStable place entry current ∧
  ∀ physical, ¬WritableBacking place entry physical →
    current.mem[physical.toNat]? = entry.mem[physical.toNat]?

structure Entry (place : Placement) (ep : UDPEndpoint) (s : Machine) : Prop where
  user : s.regs.get? .cur_privilege = some .User
  initialPC : s.regs.get? .PC = some (pc s)
  generalRegisters : ∀ reg : regidx, ∃ value, (rX_bits reg).run s = .ok value s
  extensions : ∀ current, RuntimeStable place s current →
    (currentlyEnabled .Ext_Zca).run current = .ok true current ∧
    (currentlyEnabled .Ext_Zicfilp).run current = .ok false current ∧
    (currentlyEnabled .Ext_M).run current = .ok true current ∧
    ∃ optional, (currentlyEnabled .Ext_Zmmul).run current = .ok optional current
  callerImage : ∀ i < image.length,
    (memoryView place s).byteAt (pc s + BitVec.ofNat 64 i) = image[i]!.toBitVec
  sockaddrImage : let bytes := Discv5.ShellSockaddr.RISCV64.Linux.imageBytes
    ∀ i < bytes.length,
      (memoryView place s).byteAt (sockaddrBase (pc s) + BitVec.ofNat 64 i) = bytes[i]!
  endpointImage : let bytes := Discv5.ShellEndpoint.LinuxRISCV64.imageBytes
    ∀ i < bytes.length,
      (memoryView place s).byteAt (endpointBase (pc s) + BitVec.ofNat 64 i) = bytes[i]!
  valid : ∀ region ∈ writableRegions s ++ stableRegions s, region.Valid
  baseLower : 432 ≤ (pc s).toNat
  stackLower : 208 ≤ (sp s).toNat
  codeAlignment : (pc s).toNat % 4 = 0
  stackAlignment : (sp s).toNat % 16 = 0
  loanAlignment : ∀ r ∈ [context s, input s, eventStorage s], r.base.toNat % 8 = 0
  scratchAliases : ∀ v w, inRegions (writableRegions s) v → inRegions (writableRegions s) w →
    v ≠ w → place.backing v ≠ place.backing w
  distinctScratch : ∀ v, (frame s).Contains v → ¬(eventStorage s).Contains v
  contextApart : ∀ v, (context s).Contains v → ¬(eventStorage s).Contains v
  stackApart : ∀ v, (frame s).Contains v → ¬(context s).Contains v
  stableAliases : ∀ v, inRegions (stableRegions s) v → ¬WritableBacking place s (place.backing v)
  returnAligned : Sail.BitVec.access (link s) 0 = 0#1
  returnOutside : ¬inRegions (executableRegions s) (link s)
  returnExecutable : place.mapping.executable (link s)
  exec : ∀ v, inRegions (executableRegions s) v → place.mapping.executable v
  read : ∀ v, inRegions (readableRegions s) v → place.mapping.readable v
  write : ∀ v, inRegions (writableRegions s) v → place.writable v
  ordinaryBacking : ∀ v, inRegions (writableRegions s ++ readableRegions s ++ executableRegions s) v →
    place.ordinary (place.backing v)
  dataProfile : ∀ current, RuntimeStable place s current →
    ∃ status mode, current.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
      (translationMode .User).run current = .ok mode current
  dataUnmasked : ∀ current, RuntimeStable place s current → ∀ a, inRegions (readableRegions s) a →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run current = .ok (.Virtaddr a) current
  contiguous : ∀ a w, (w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8) →
    ((w ≤ 4 ∧ Span (sockaddrCode s) a w) ∨ (w ≤ 4 ∧ Span (endpointCode s) a w) ∨
      (a.toNat % w = 0 ∧ ∀ i < w, inRegions (writableRegions s ++ readableRegions s ++ executableRegions s)
        (a + BitVec.ofNat 64 i))) →
    ∀ i < w, place.backing (a + BitVec.ofNat 64 i) = place.backing a + BitVec.ofNat 64 i
  fetchRAM : ∀ current, RuntimeStable place s current →
    ∀ a w, (w = 2 ∨ w = 4) → (∀ i < w, inRegions (executableRegions s) (a + BitVec.ofNat 64 i)) →
    ReadAt (memoryView place current) current a (place.backing a) w (.InstructionFetch ())
  loadRAM : ∀ current, RuntimeStable place s current →
    ∀ a w, (w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8) → a.toNat % w = 0 →
    (∀ i < w, inRegions (readableRegions s) (a + BitVec.ofNat 64 i)) →
    ReadAt (memoryView place current) current a (place.backing a) w (.Load .Data)
  storeRAM : ∀ current, RuntimeStable place s current →
    ∀ a w, (w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8) → a.toNat % w = 0 →
    (∀ i < w, inRegions (writableRegions s) (a + BitVec.ofNat 64 i)) →
    OrdinaryWrite current a (place.backing a) w
  encoded : Discv5.ShellSockaddr.RISCV64.Linux.Encoded (sockaddrPlacement place s) s ep

end Discv5.ShellOpen.RISCV64.Linux
