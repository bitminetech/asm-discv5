import Models.RISCV64MetadataFrame
import Models.Discv5ShellSendRISCV64LinuxRegisters

noncomputable section

namespace Discv5.ShellSend.RISCV64.Linux

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (pc sp link)
open Discv5.ENREndpoint.RISCV64 (OrdinaryWrite)

def childPlacement (place : Placement) (s : Machine) :
    Discv5.ShellSockaddr.RISCV64.Linux.Placement :=
  ⟨currentView place s, place.backing, place.ordinary, place.writable⟩

def childCode (s : Machine) : Region :=
  Discv5.ShellSockaddr.RISCV64.Linux.code (childBase (pc s))

def returnCode (s : Machine) : Region := ⟨link s, 2⟩
def scratch (s : Machine) : List Region := [frame s, eventStorage s]
def immutable (s : Machine) (action : Action) : List Region :=
  [code (pc s), childCode s, returnCode s, context s, actionStorage s action]

def physicalOf (place : Placement) (region : Region) (p : Address) : Prop :=
  ∃ v, region.Contains v ∧ place.backing v = p

def WritableByte (place : Placement) (s : Machine) (p : Address) : Prop :=
  ∃ r ∈ scratch s, physicalOf place r p

def Readable (s : Machine) (action : Action) (v : Address) : Prop :=
  ∃ r ∈ [frame s, context s, actionStorage s action], r.Contains v

def Executable (s : Machine) (v : Address) : Prop :=
  (code (pc s)).Contains v ∨ (childCode s).Contains v

def Writable (s : Machine) (v : Address) : Prop :=
  ∃ r ∈ scratch s, r.Contains v

def RuntimeStable (place : Placement) (entry current : Machine) : Prop :=
  current.regs.get? .cur_privilege = entry.regs.get? .cur_privilege ∧
  current.tags = entry.tags ∧ MetadataFrame place.ordinary entry current

def encodeSocket (place : Placement) (s : Machine) (socket : Socket) : Prop :=
  mappedBytes (currentView place s) (contextAddress s) 8 = socket.descriptor.toBitVec ∧
  mappedBytes (currentView place s) (contextAddress s + 8#64) 8 = socket.family.toBitVec

def encodeEndpoint (place : Placement) (s : Machine) (endpoint : Discv5.ShellSockaddr.UDPEndpoint) : Prop :=
  let p := actionAddress s + 16#64
  let mapping := currentView place s
  let f := Discv5.ShellSockaddr.RISCV64.Linux.fields mapping p
  match endpoint with
  | .ipv4 e port => e.udp = some port ∧ f.family = 4#64 ∧ f.port.truncate 16 = port.toBitVec ∧
    ∀ i : Fin 4, mapping.byteAt (p + BitVec.ofNat 64 (16 + i.val)) = e.ip[i].toBitVec
  | .ipv6 e port => e.udp = some port ∧ f.family = 6#64 ∧ f.port.truncate 16 = port.toBitVec ∧
    ∀ i : Fin 16, mapping.byteAt (p + BitVec.ofNat 64 (16 + i.val)) = e.ip[i].toBitVec

def encodeAction (place : Placement) (s : Machine) : Action → Prop
  | .other kind => mappedBytes (currentView place s) (actionAddress s + 8#64) 8 = kind.toBitVec
  | .send endpoint payload =>
    mappedBytes (currentView place s) (actionAddress s + 8#64) 8 = 1#64 ∧
    encodeEndpoint place s endpoint ∧
    mappedBytes (currentView place s) (actionAddress s + 48#64) 8 = BitVec.ofNat 64 payload.length ∧
    readBytes place s (actionAddress s + 56#64) payload.length = payload

def encodeEvent (place : Placement) (initial final : Machine) (event : SentEvent) : Prop :=
  mappedBytes (currentView place final) (eventAddress initial) 8 = event.size.toBitVec ∧
  mappedBytes (currentView place final) (eventAddress initial + 8#64) 8 = event.kind.toBitVec ∧
  mappedBytes (currentView place final) (eventAddress initial + 16#64) 8 = event.error.toBitVec

structure Entry (place : Placement) (table : DescriptorTable) (socket : Socket)
    (action : Action) (s : Machine) : Prop where
  user : s.regs.get? .cur_privilege = some .User
  initialPC : s.regs.get? .PC = some (pc s)
  fullRegisters : ∃ registers, agrees s registers
  extensions : ∀ current, RuntimeStable place s current →
    (currentlyEnabled .Ext_Zca).run current = .ok true current ∧
    (currentlyEnabled .Ext_Zicfilp).run current = .ok false current
  callerImage : ∀ i < image.length,
    (currentView place s).byteAt (pc s + BitVec.ofNat 64 i) = image[i]!.toBitVec
  childImage : let bytes := Discv5.ShellSockaddr.RISCV64.Linux.imageBytes
    ∀ i < bytes.length,
      (currentView place s).byteAt (childBase (pc s) + BitVec.ofNat 64 i) = bytes[i]!
  valid : ∀ region ∈ scratch s ++ immutable s action, region.Valid
  baseLower : 720 ≤ (pc s).toNat
  stackLower : 192 ≤ (sp s).toNat
  codeAlignment : (pc s).toNat % 4 = 0
  stackAlignment : (sp s).toNat % 16 = 0
  loanAlignment : ∀ r ∈ [context s, actionStorage s action, eventStorage s], r.base.toNat % 8 = 0
  scratchAliases : ∀ v w, Writable s v → Writable s w → v ≠ w → place.backing v ≠ place.backing w
  distinctScratch : ∀ v, (frame s).Contains v → ¬(eventStorage s).Contains v
  stableAliases : ∀ region ∈ immutable s action, ∀ p, physicalOf place region p → ¬WritableByte place s p
  returnAligned : Sail.BitVec.access (link s) 0 = 0#1
  returnOutside : ¬Executable s (link s)
  returnExecutable : place.mapping.executable (link s)
  exec : ∀ v, Executable s v → place.mapping.executable v
  read : ∀ v, Readable s action v → place.mapping.readable v
  write : ∀ v, Writable s v → place.writable v
  ordinaryBacking : ∀ v, Writable s v ∨ Readable s action v ∨ Executable s v →
    place.ordinary (place.backing v)
  dataProfile : ∀ current, RuntimeStable place s current →
    ∃ status mode, current.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
      (translationMode .User).run current = .ok mode current
  dataUnmasked : ∀ current, RuntimeStable place s current → ∀ a, Readable s action a →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run current = .ok (.Virtaddr a) current
  granuleContiguous : ∀ a w, (w = 2 ∨ w = 4 ∨ w = 8) → a.toNat % w = 0 →
    (∀ i < w, Executable s (a + BitVec.ofNat 64 i) ∨ Readable s action (a + BitVec.ofNat 64 i) ∨
      Writable s (a + BitVec.ofNat 64 i)) →
    ∀ i < w, place.backing (a + BitVec.ofNat 64 i) = place.backing a + BitVec.ofNat 64 i
  childTextContiguous : ∀ address width, (width = 2 ∨ width = 4) →
    Span (childCode s) address width → ∀ i < width,
      place.backing (address + BitVec.ofNat 64 i) = place.backing address + BitVec.ofNat 64 i
  fetchRAM : ∀ current, RuntimeStable place s current →
    ∀ a w, (w = 2 ∨ w = 4) → (∀ i < w, Executable s (a + BitVec.ofNat 64 i)) →
    ReadAt (currentView place current) current a (place.backing a) w (.InstructionFetch ())
  loadRAM : ∀ current, RuntimeStable place s current →
    ∀ a w, (w = 4 ∨ w = 8) → a.toNat % w = 0 →
    (∀ i < w, Readable s action (a + BitVec.ofNat 64 i)) →
    ReadAt (currentView place current) current a (place.backing a) w (.Load .Data)
  storeRAM : ∀ current, RuntimeStable place s current →
    ∀ a w, (w = 2 ∨ w = 4 ∨ w = 8) → a.toNat % w = 0 →
    (∀ i < w, Writable s (a + BitVec.ofNat 64 i)) →
    OrdinaryWrite current a (place.backing a) w
  owns : Owns table socket
  wellFormed : action.WellFormed
  socketEncoding : encodeSocket place s socket
  actionEncoding : encodeAction place s action

end Discv5.ShellSend.RISCV64.Linux
