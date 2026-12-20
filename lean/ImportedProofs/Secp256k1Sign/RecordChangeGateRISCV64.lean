import ImportedProofs.Secp256k1Sign.RecordChangeSetupRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeAcrossRISCV64

namespace Discv5.RecordChange.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild (Input StateInput stateAt)
open Discv5.RecordBuild.Change
open Discv5.EntrySet.RISCV64
open Discv5.Bucket.RISCV64 (Placement savedGpr view)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)

set_option maxHeartbeats 4200000
set_option maxRecDepth 36000
attribute [local irreducible] toEndpoint toEntry

variable {s : CPU} {e : EntrySet.Entry} {req : Request}
    {layout : TranslatedMemory} {m : RegisterMachine} {p : Placement}
    {x : Input} {sk : Vector UInt8 32}

variable {initial : CPU}

open Discv5.Baseline (Address)
variable {live : Address → Prop}

private theorem reg_eq {z : Option Addr} {v : Addr} (eq : z.map id = some v) : z = some v := by
  rwa [Option.map_id] at eq

def entrySite (initial : CPU) (e : EntrySet.Entry) : EntryAccess.Layout :=
  ⟨initial.pc + relative .entry,frameSP initial,rootPtr initial,initial.pc + 100,
        initial.reg 11 + 24,e.key.length,initial.reg 11 + 48,e.value.length⟩

theorem AfterSave.entry_from_caller (h : AfterSave initial s x (.entry e) sk)
    (mapping : VirtualState layout m (toEntry initial.pc s))
    (physical : ∀ a, p.physical a = layout.backing a)
    (visible : ∀ i < 48 + e.value.length, layout.observed (initial.reg 11 + BitVec.ofNat 64 i))
    (observed : ∀ i < 2096, layout.observed (rootPtr initial + BitVec.ofNat 64 i))
    {old : RegisterMachine} (resident : Retained live (view p old).byteAt (view p m).byteAt)
    (images : EntryAccess.Grant p old (entrySite initial e))
    (code0 : covers live (entrySite initial e).ip (Discv5.EntrySet.RISCV64.image).length)
    (code1 : covers live (EntrySet.RISCV64.copyPC (entrySite initial e).ip) (Discv5.Copy.Image.riscv64).length)
    (platform : Boundary p m (initial.pc + relative .entry))
    (separate : ∀ i < 2096, i < 496 ∨ 2040 ≤ i →
      ¬OwnsWrite p m (p.physical (stateAddress m + BitVec.ofNat 64 i))) :
    EntryAccess.layout m (initial.pc + relative .entry) = entrySite initial e ∧
    EntryRun p (initial.pc + relative .entry) m initial.mem x (.entry e) sk
      (window s.mem.read8 (s.reg 19)) := by
  have grant := images.rebase resident code0 code1
  unfold entrySite at grant
  rw [← h.regs.1,← h.regs.2.2.1,← h.regs.2.2.2.1] at grant
  rw [← h.regs.2.2.1] at visible
  rw [← h.regs.2.2.2.1] at observed
  have valid := h.event.valid
  have evt := h.event
  cases evt with
  | endpoint _ impossible => cases impossible
  | entry tag _ fields =>
    obtain ⟨_,kn,vn⟩ := entry_event h.pc tag mapping physical visible valid.1 fields
    obtain ⟨ip,back,root,ptr,keySize,valuePtr,valueSize,sp,mem⟩ := enter_entry s initial.pc h.pc (by rw [kind,tag];decide)
    have r1 : m.regs.get? .x1 = some ((toEntry initial.pc s).reg 1) := reg_eq (mapping.regs.gprs 1)
    rw [back] at r1
    have r2 : m.regs.get? .x2 = some ((toEntry initial.pc s).reg 2) := reg_eq (mapping.regs.gprs 2)
    rw [sp] at r2
    have r10 : m.regs.get? .x10 = some ((toEntry initial.pc s).reg 10) := reg_eq (mapping.regs.gprs 10)
    rw [root] at r10
    have r11 : m.regs.get? .x11 = some ((toEntry initial.pc s).reg 11) := reg_eq (mapping.regs.gprs 11)
    rw [ptr] at r11
    have r13 : m.regs.get? .x13 = some ((toEntry initial.pc s).reg 13) := reg_eq (mapping.regs.gprs 13)
    rw [valuePtr] at r13
    constructor
    · rw [entrySite,← h.regs.1,← h.regs.2.2.1,← h.regs.2.2.2.1]
      rw [EntryAccess.layout,kn,vn]
      simp only [keyLoan,valueLoan,r13,stackPointer,stateAddress,link,r1,r2,r10,r11,Option.getD_some]
    · exact h.entry mapping physical visible observed grant platform separate

def endpointSite (initial : CPU) : EndpointAccess.Layout :=
  ⟨initial.pc + relative .endpoint,frameSP initial,rootPtr initial,initial.pc + 80,
        initial.reg 11 + 16⟩

theorem AfterSave.endpoint_from_caller (h : AfterSave initial s x req sk)
    (endpoint : req.endpoint = true)
    (mapping : VirtualState layout m (toEndpoint initial.pc s))
    (physical : ∀ a, p.physical a = layout.backing a)
    (visible : ∀ i < 48, layout.observed (initial.reg 11 + BitVec.ofNat 64 i))
    (observed : ∀ i < 2096, layout.observed (rootPtr initial + BitVec.ofNat 64 i))
    {old : RegisterMachine} (resident : Retained live (view p old).byteAt (view p m).byteAt)
    (images : EndpointAccess.Grant p old (endpointSite initial))
    (code0 : covers live (endpointSite initial).ip (Discv5.SetEndpoint.RISCV64.image).length)
    (code1 : covers live (SetEndpoint.RISCV64.entrySetPC (endpointSite initial).ip) (Discv5.EntrySet.Image.riscv64).length)
    (code2 : covers live (Discv5.EntrySet.RISCV64.copyPC (SetEndpoint.RISCV64.entrySetPC (endpointSite initial).ip)) (Discv5.Copy.Image.riscv64).length)
    (code3 : covers live (SetEndpoint.RISCV64.storeBEPC (endpointSite initial).ip) ((Discv5.StoreBE.RISCV64.imageBytes.map UInt8.ofBitVec)).length)
    (constants : ∀ d ∈ SetEndpoint.RISCV64.literalBindings, covers live (SetEndpoint.RISCV64.literalRegion (endpointSite initial).ip d).base d.2.length)
    (platform : SetEndpoint.RISCV64.Boundary p m (initial.pc + relative .endpoint))
    (separate : ∀ i < 2096, i < 496 ∨ 2040 ≤ i →
      ¬SetEndpoint.RISCV64.OwnsPhysical p m (p.physical (stateAddress m + BitVec.ofNat 64 i))) :
    EndpointAccess.layout m (initial.pc + relative .endpoint) = endpointSite initial ∧
    (SetEndpoint.RISCV64.family p m,SetEndpoint.RISCV64.port p m) = req.header ∧
    EndpointRun p (initial.pc + relative .endpoint) m initial.mem x req sk
      (window s.mem.read8 (s.reg 19)) := by
  have grant := images.rebase resident code0 code1 code2 code3 constants
  unfold endpointSite at grant
  rw [← h.regs.1,← h.regs.2.2.1,← h.regs.2.2.2.1] at grant
  rw [← h.regs.2.2.1] at visible
  rw [← h.regs.2.2.2.1] at observed
  have valid := h.event.valid
  have evt := h.event
  cases evt with
  | entry => contradiction
  | endpoint tag fields =>
    have header := (endpoint_event h.pc tag mapping physical visible fields).2
    obtain ⟨ip,back,root,ptr,sp,mem⟩ := enter_endpoint s initial.pc h.pc tag
    have r1 : m.regs.get? .x1 = some ((toEndpoint initial.pc s).reg 1) := reg_eq (mapping.regs.gprs 1)
    rw [back] at r1
    have r2 : m.regs.get? .x2 = some ((toEndpoint initial.pc s).reg 2) := reg_eq (mapping.regs.gprs 2)
    rw [sp] at r2
    have r10 : m.regs.get? .x10 = some ((toEndpoint initial.pc s).reg 10) := reg_eq (mapping.regs.gprs 10)
    rw [root] at r10
    have r11 : m.regs.get? .x11 = some ((toEndpoint initial.pc s).reg 11) := reg_eq (mapping.regs.gprs 11)
    rw [ptr] at r11
    constructor
    · rw [endpointSite,← h.regs.1,← h.regs.2.2.1,← h.regs.2.2.2.1]
      simp only [EndpointAccess.layout,SetEndpoint.RISCV64.stackPointer,SetEndpoint.RISCV64.stateAddress,
        SetEndpoint.RISCV64.endpointAddress,stackPointer,stateAddress,link,r1,r2,r10,r11,Option.getD_some]
    · refine ⟨header,?_⟩
      exact h.endpoint endpoint mapping physical visible observed grant platform separate

end Discv5.RecordChange.RISCV64
