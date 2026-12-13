import Proofs.Discv5IDVerifyRISCV64CopiesRun

namespace Discv5.IDVerify.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Copy.RISCV64 (Placement Entry input output codeRegion CodeLoaded LinuxBoundary)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerWrite SamePermission WrapperFetchPermission)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Baseline (Region)

def CopyEdge.payloadOffset : CopyEdge → Nat
  | .domain => 0
  | .challenge => 27
  | .ephemeral => 90
  | .destination => 123

def CopyEdge.sourceAddress (copy : CopyEdge) (s : CPU) : Addr :=
  match copy with
  | .domain => s.pc - 512
  | .challenge => s.reg 11
  | .ephemeral => s.reg 12 + 160
  | .destination => s.reg 13

def CopyEdge.payloadAddress (copy : CopyEdge) (s : CPU) : Addr :=
  frameSP s + 112 + BitVec.ofNat 64 copy.payloadOffset

structure PrefixRegisters (copy : CopyEdge) (initial current : CPU) : Prop where
  stack : current.reg 2 = frameSP initial
  challenge : current.reg 19 = initial.reg 11
  ephemeral : current.reg 20 = initial.reg 12 + 160
  destination : current.reg 21 = initial.reg 13
  cursor : copy ≠ .domain → current.reg 10 = copy.payloadAddress initial
  domainPC : copy = .domain → current.pc = initial.pc + 0x2a

theorem PrefixRegisters.arguments {copy : CopyEdge} {initial current : CPU}
    (state : PrefixRegisters copy initial current) :
    (copy.edge.argumentValues current).1 = copy.payloadAddress initial ∧
      (copy.edge.argumentValues current).2.1 = copy.sourceAddress initial := by
  cases copy with
  | domain =>
    change current.reg 2 + 112 = frameSP initial + 112 + 0#64 ∧ current.pc - 554 = initial.pc - 512
    rw [state.stack, BitVec.add_zero, state.domainPC rfl]
    exact ⟨rfl, by bv_omega⟩
  | challenge => exact ⟨state.cursor (by intro h; cases h), state.challenge⟩
  | ephemeral => exact ⟨state.cursor (by intro h; cases h), state.ephemeral⟩
  | destination => exact ⟨state.cursor (by intro h; cases h), state.destination⟩

private theorem PrefixRegisters.advance {copy following : CopyEdge} {initial current out : CPU}
    (incoming : PrefixRegisters copy initial current) (kept : CopySaved current out)
    (stack : out.reg 2 = current.reg 2)
    (cursor : out.reg 10 = (copy.edge.argumentValues current).1 + BitVec.ofNat 64 copy.size)
    (next : copy.payloadOffset + copy.size = following.payloadOffset) (later : following ≠ .domain) :
    PrefixRegisters following initial out := by
  refine ⟨stack.trans incoming.stack, kept.challenge.trans incoming.challenge,
    kept.ephemeral.trans incoming.ephemeral, kept.destination.trans incoming.destination, ?_,
    fun eq => (later eq).elim⟩
  intro _
  rw [cursor, incoming.arguments.1]
  unfold CopyEdge.payloadAddress
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, next]

theorem CopyPrefix.registers {layout : TranslatedMemory} {ordinary : Addr → Prop} {entered : RegisterMachine}
    {initial current : CPU} {linked : LinkLayout} {copy : CopyEdge} {m : RegisterMachine}
    {peers : ∀ copy, CopyPeers layout ordinary linked copy} {prefixPeers : List (Option (PeerWrite layout ordinary))}
    (priorSteps : CopyPrefix layout ordinary entered initial linked peers prefixPeers copy m current) :
    PrefixRegisters copy initial current := by
  induction priorSteps with
  | start =>
    have entry := entry_effect initial
    exact ⟨entry.stack, entry.challenge, entry.ephemeral, entry.destination, fun h => (h rfl).elim, fun _ => entry.pc⟩
  | challenge _ ran ih => exact ih.advance ran.registers ran.stack ran.cursor rfl (by intro h; cases h)
  | ephemeral _ ran ih => exact ih.advance ran.registers ran.stack ran.cursor rfl (by intro h; cases h)
  | destination _ ran ih => exact ih.advance ran.registers ran.stack ran.cursor rfl (by intro h; cases h)

theorem CopyPrefix.wrapper_byte {layout : TranslatedMemory} {ordinary : Addr → Prop} {entered : RegisterMachine}
    {initial current : CPU} {linked : LinkLayout} {copy : CopyEdge} {m : RegisterMachine}
    {peers : ∀ copy, CopyPeers layout ordinary linked copy} {prefixPeers : List (Option (PeerWrite layout ordinary))}
    (priorSteps : CopyPrefix layout ordinary entered initial linked peers prefixPeers copy m current)
    (a : Addr) (observed : layout.observed a)
    (offSaved : ∀ i < 104, a ≠ frameSP initial + BitVec.ofNat 64 i)
    (offPayload : ∀ i < 155, a ≠ frameSP initial + 112 + BitVec.ofNat 64 i) :
    current.mem.read8 a = initial.mem.read8 a := by
  have outside (part : CopyEdge) :
      ∀ i < part.size, a ≠ part.payloadAddress initial + BitVec.ofNat 64 i := by
    intro i within
    unfold CopyEdge.payloadAddress
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply offPayload
    cases part <;> simp only [CopyEdge.size, CopyEdge.payloadOffset] at within ⊢ <;> omega
  induction priorSteps with
  | start => exact saved_frame_keeps initial a offSaved
  | challenge prior ran ih =>
    exact (ran.payload.frame a observed (prior.registers.arguments.1.symm ▸ outside .domain)).trans ih
  | ephemeral prior ran ih =>
    exact (ran.payload.frame a observed (prior.registers.arguments.1.symm ▸ outside .challenge)).trans ih
  | destination prior ran ih =>
    exact (ran.payload.frame a observed (prior.registers.arguments.1.symm ▸ outside .ephemeral)).trans ih

theorem retained_fetch {initial current : CPU} {addr : Addr}
    (permissions : SamePermission initial current)
    (same : ∀ j < 4, current.mem.read8 (addr + BitVec.ofNat 64 j) = initial.mem.read8 (addr + BitVec.ofNat 64 j))
    (initialFetch : WrapperFetchPermission {initial with pc := addr}) :
    WrapperFetchPermission {current with pc := addr} ∧
      instructionBits current.mem addr = instructionBits initial.mem addr := by
  have zero := same 0 (by decide)
  have first : current.mem.read16 addr = initial.mem.read16 addr := by
    unfold Arm64.Memory.read16
    rw [zero, same 1 (by decide)]
  have word : current.mem.read32 addr = initial.mem.read32 addr := by
    unfold Arm64.Memory.read32
    rw [zero, same 1 (by decide), same 2 (by decide), same 3 (by decide)]
  have exec (a : Addr) (n : Nat) (loaded : initial.mem.canExec a n = true) : current.mem.canExec a n = true := by
    apply (Crypto.ARM64.Imported.allPerm_true_iff current.mem (·.x) a n).mpr
    intro i inside
    rw [← permissions]
    exact (Crypto.ARM64.Imported.allPerm_true_iff initial.mem (·.x) a n).mp loaded i inside
  refine ⟨⟨fun aligned => exec _ _ (initialFetch.word aligned), fun unaligned => exec _ _ (initialFetch.low unaligned), ?_⟩, ?_⟩
  · intro unaligned notCompressed
    exact exec _ _ (initialFetch.high unaligned (first ▸ notCompressed))
  · simp only [instructionBits, first, word]

structure CallerCode (layout : TranslatedMemory) (linked : LinkLayout) (s : CPU) : Prop where
  site : ∀ i ∈ sites linked,
    let addr := linkedAddress linked + BitVec.ofNat 64 i.offset
    addr.toNat % 2 = 0 ∧ WrapperFetchPermission {s with pc := addr} ∧
      instructionBits s.mem addr = i.encoding.fetchResult
  observed : ∀ j < (image linked).length, layout.observed (linkedAddress linked + BitVec.ofNat 64 j)
  saveApart : ∀ j < (image linked).length, ∀ i < 104,
    linkedAddress linked + BitVec.ofNat 64 j ≠ frameSP s + BitVec.ofNat 64 i
  payloadApart : ∀ j < (image linked).length, ∀ i < 155,
    linkedAddress linked + BitVec.ofNat 64 j ≠ frameSP s + 112 + BitVec.ofNat 64 i

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4500000 in
theorem site_fetch_bytes (linked : LinkLayout) :
    ∀ site ∈ sites linked, site.offset + 4 ≤ (image linked).length := by
  cases linked <;> decide +kernel

theorem CallerCode.retained_sites {layout : TranslatedMemory} {linked : LinkLayout} {initial out : CPU}
    (loaded : CallerCode layout linked initial) (permissions : SamePermission initial out)
    (preserved : ∀ j < (image linked).length,
      out.mem.read8 (linkedAddress linked + BitVec.ofNat 64 j) =
        initial.mem.read8 (linkedAddress linked + BitVec.ofNat 64 j)) :
    ∀ i ∈ sites linked,
      let addr := linkedAddress linked + BitVec.ofNat 64 i.offset
      addr.toNat % 2 = 0 ∧ WrapperFetchPermission {out with pc := addr} ∧
        instructionBits out.mem addr = i.encoding.fetchResult := by
  intro site member
  obtain ⟨aligned, executable, bits⟩ := loaded.site site member
  have fits := site_fetch_bytes linked site member
  have same : ∀ j < 4, out.mem.read8 (linkedAddress linked + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 j) =
      initial.mem.read8 (linkedAddress linked + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 j) := by
    intro j within
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact preserved (site.offset + j) (by omega)
  obtain ⟨code, equal⟩ := retained_fetch permissions same executable
  exact ⟨aligned, code, equal.trans bits⟩

theorem CopyPrefix.caller_code {layout : TranslatedMemory} {ordinary : Addr → Prop} {entered : RegisterMachine}
    {initial current : CPU} {linked : LinkLayout} {copy : CopyEdge} {m : RegisterMachine}
    {peers : ∀ copy, CopyPeers layout ordinary linked copy} {prefixPeers : List (Option (PeerWrite layout ordinary))}
    (prior : CopyPrefix layout ordinary entered initial linked peers prefixPeers copy m current)
    (permissions : SamePermission initial current) (loaded : CallerCode layout linked initial) :
    ∀ i ∈ sites linked,
      let addr := linkedAddress linked + BitVec.ofNat 64 i.offset
      addr.toNat % 2 = 0 ∧ WrapperFetchPermission {current with pc := addr} ∧
        instructionBits current.mem addr = i.encoding.fetchResult :=
  loaded.retained_sites permissions fun j inside =>
    prior.wrapper_byte _ (loaded.observed j inside) (loaded.saveApart j inside) (loaded.payloadApart j inside)

def CopyEdge.sourceRegion (copy : CopyEdge) (s : CPU) : Region :=
  ⟨copy.sourceAddress s, copy.size⟩

def CopyEdge.payloadRegion (copy : CopyEdge) (s : CPU) : Region :=
  ⟨copy.payloadAddress s, copy.size⟩

structure CopyLoader (layout : TranslatedMemory) (ordinary : Addr → Prop)
    (p : Placement) (entered : RegisterMachine) (linked : LinkLayout)
    (initial : CPU) (copy : CopyEdge) (backing : Addr) : Prop where
  loaded : CodeLoaded p (copy.address linked (linkedAddress linked)) entered
  copyCodeSavedApart : ∀ i : Fin Discv5.Copy.RISCV64.imageBytes.length,
    let a := copy.address linked (linkedAddress linked) + BitVec.ofNat 64 i.val
    ∀ j < 104, a ≠ frameSP initial + BitVec.ofNat 64 j
  copyCodePayloadApart : ∀ i : Fin Discv5.Copy.RISCV64.imageBytes.length,
    let a := copy.address linked (linkedAddress linked) + BitVec.ofNat 64 i.val
    ∀ j < 155, a ≠ frameSP initial + 112 + BitVec.ofNat 64 j
  linux : ∀ native, SystemRegistersAgree entered native → RAMFrame ordinary entered native →
    LinuxBoundary p native (codeRegion (copy.address linked (linkedAddress linked)))
      (copy.sourceRegion initial) (copy.payloadRegion initial)
  sourceFit : (copy.sourceRegion initial).Valid
  payloadFit : (copy.payloadRegion initial).Valid
  windowsApart : (copy.sourceRegion initial).Disjoint (copy.payloadRegion initial)
  codeApart : (codeRegion (copy.address linked (linkedAddress linked))).Disjoint (copy.payloadRegion initial)
  stack : (frameSP initial).toNat % 16 = 0
  linkExec : p.executable (linkedAddress linked + copy.resume)
  backingSpan : layout.StoreSpan (copy.payloadAddress initial) backing copy.size
  fetchObserved : ∀ a, (codeRegion (copy.address linked (linkedAddress linked))).Contains a → layout.observed a
  sourceObserved : ∀ a, (copy.sourceRegion initial).Contains a → layout.observed a

theorem CopyPrefix.native_regions {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {entered native m : RegisterMachine} {initial current : CPU} {linked : LinkLayout} {copy : CopyEdge}
    {peers : ∀ c, CopyPeers layout ordinary linked c} {prefixPeers : List (Option (PeerWrite layout ordinary))}
    (prior : CopyPrefix layout ordinary entered initial linked peers prefixPeers copy m current)
    (view : VirtualState layout native
      (copy.edge.entryState linked (linkedAddress linked) (copy.edge.prepare current))) :
    input native = copy.sourceRegion initial ∧ Discv5.Copy.RISCV64.output native = copy.payloadRegion initial := by
  obtain ⟨destination, source, count, _⟩ := copy.entered_arguments view
  obtain ⟨dst, src⟩ := prior.registers.arguments
  constructor
  · change (⟨Discv5.Copy.RISCV64.sourcePointer native, (Discv5.Copy.RISCV64.output native).size⟩ : Region) = _
    rw [source, src, count]
    rfl
  · change (⟨Discv5.Copy.RISCV64.pointer native, (Discv5.Copy.RISCV64.output native).size⟩ : Region) = _
    rw [destination, dst, count]
    rfl

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4500000 in
theorem edge_sites (edge : Edge) (linked : LinkLayout) :
    ∀ site ∈ edge.site linked :: edge.arguments linked, site ∈ sites linked := by
  intro site member
  rcases List.mem_cons.mp member with equal | argument
  · subst site
    cases edge <;> first
      | exact List.getElem_mem (l := sites linked) (n := 24) (by simp [sites])
      | exact List.getElem_mem (l := sites linked) (n := 27) (by simp [sites])
      | exact List.getElem_mem (l := sites linked) (n := 30) (by simp [sites])
      | exact List.getElem_mem (l := sites linked) (n := 33) (by simp [sites])
      | exact List.getElem_mem (l := sites linked) (n := 38) (by simp [sites])
      | exact List.getElem_mem (l := sites linked) (n := 43) (by simp [sites])
  · cases edge <;> exact List.mem_of_mem_drop (List.mem_of_mem_take argument)

theorem CopyPrefix.open_copy {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {p : Placement} {entered m : RegisterMachine} {initial current : CPU} {linked : LinkLayout}
    {copy : CopyEdge} {backing : Addr} {peers : ∀ c, CopyPeers layout ordinary linked c}
    {prefixPeers : List (Option (PeerWrite layout ordinary))}
    (prior : CopyPrefix layout ordinary entered initial linked peers prefixPeers copy m current)
    (state : StageState layout ordinary entered initial current m)
    (pc : current.pc = linkedAddress linked + BitVec.ofNat 64 copy.edge.setupOffset)
    (caller : CallerCode layout linked initial)
    (mapping : ∀ a, p.physical a = layout.backing a)
    (initialView : VirtualState layout entered initial)
    (loader : CopyLoader layout ordinary p entered linked initial copy backing) :
    CopyGrants layout ordinary p entered linked copy current backing := by
  have registers := prior.registers
  refine ⟨fun i h => prior.caller_code state.permissions caller i (edge_sites copy.edge linked i h),
    ?_, registers.arguments.1.symm ▸ loader.backingSpan, loader.fetchObserved, ?_, ?_⟩
  · intro native view sys frame
    obtain ⟨src, dst⟩ := prior.native_regions view
    have prepared := (copy.edge.arguments_effect current).2
    have loaded : CodeLoaded p (copy.address linked (linkedAddress linked)) native := by
      intro i
      let base := copy.address linked (linkedAddress linked)
      let a := base + BitVec.ofNat 64 i.val
      have observed : layout.observed a := by
        apply loader.fetchObserved
        have fit := (copy.native_geometry linked).1
        have within := i.isLt
        change i.val < 20 at within
        change base.toNat + 20 ≤ 2 ^ 64 at fit
        change base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + 20
        dsimp only [a]
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      have unchanged :
          (copy.edge.entryState linked (linkedAddress linked) (copy.edge.prepare current)).mem = current.mem := by
        simp only [Edge.entryState, CPU.put]
        exact prepared.2
      have value := loader.loaded i
      change Discv5.Copy.RISCV64.virtualMemory p entered a = _ at value
      change Discv5.Copy.RISCV64.virtualMemory p native a = _
      unfold Discv5.Copy.RISCV64.virtualMemory at value ⊢
      rw [mapping] at value ⊢
      change (entered.mem[(layout.backing a).toNat]?).getD 0 = _ at value
      change (native.mem[(layout.backing a).toNat]?).getD 0 = _
      rw [initialView.ram a observed] at value
      rw [view.ram a observed, unchanged, prior.wrapper_byte a observed
        (loader.copyCodeSavedApart i) (loader.copyCodePayloadApart i)]
      exact value
    apply copy.native_entry linked view (copy.edge.prepared_pc linked _ current pc) loaded
    · exact src.symm ▸ loader.sourceFit
    · exact dst.symm ▸ loader.payloadFit
    · exact src.symm ▸ dst.symm ▸ loader.windowsApart
    · exact dst.symm ▸ loader.codeApart
    · rw [prepared.1 2 (by decide) (by decide) (by decide) (by decide), registers.stack]
      exact loader.stack
    · exact loader.linkExec
    · exact src.symm ▸ dst.symm ▸ loader.linux native sys frame
  · intro native view a within
    exact loader.sourceObserved a ((prior.native_regions view).1 ▸ within)
  · intro i within
    rw [registers.arguments.2]
    apply loader.sourceObserved
    unfold CopyEdge.sourceRegion Region.Contains
    have fit := loader.sourceFit
    change (copy.sourceAddress initial).toNat + copy.size ≤ 2 ^ 64 at fit
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega


theorem CopyPrefix.destination_byte {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {entered m final : RegisterMachine} {initial current out : CPU} {linked : LinkLayout}
    {peers : ∀ c, CopyPeers layout ordinary linked c} {prefixPeers : List (Option (PeerWrite layout ordinary))}
    (prior : CopyPrefix layout ordinary entered initial linked peers prefixPeers .destination m current)
    (ran : CopyStage layout ordinary entered initial linked .destination (peers .destination) m final current out)
    (a : Addr) (observed : layout.observed a)
    (offSaved : ∀ i < 104, a ≠ frameSP initial + BitVec.ofNat 64 i)
    (offPayload : ∀ i < 155, a ≠ frameSP initial + 112 + BitVec.ofNat 64 i) :
    out.mem.read8 a = initial.mem.read8 a := by
  have outside : ∀ j < (CopyEdge.destination).size,
      a ≠ (CopyEdge.destination).payloadAddress initial + BitVec.ofNat 64 j := by
    intro j within
    unfold CopyEdge.payloadAddress
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply offPayload
    change j < 32 at within
    change 123 + j < 155
    omega
  have frame := ran.payload.frame a observed (prior.registers.arguments.1.symm ▸ outside)
  exact frame.trans (prior.wrapper_byte a observed offSaved offPayload)

theorem CopyPrefix.destination_code {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {entered m final : RegisterMachine} {initial current out : CPU} {linked : LinkLayout}
    {peers : ∀ c, CopyPeers layout ordinary linked c} {prefixPeers : List (Option (PeerWrite layout ordinary))}
    (prior : CopyPrefix layout ordinary entered initial linked peers prefixPeers .destination m current)
    (ran : CopyStage layout ordinary entered initial linked .destination (peers .destination) m final current out)
    (loaded : CallerCode layout linked initial) :
    ∀ i ∈ sites linked,
      let addr := linkedAddress linked + BitVec.ofNat 64 i.offset
      addr.toNat % 2 = 0 ∧ WrapperFetchPermission {out with pc := addr} ∧
        instructionBits out.mem addr = i.encoding.fetchResult :=
  loaded.retained_sites ran.after.permissions fun j inside =>
    prior.destination_byte ran _ (loaded.observed j inside) (loaded.saveApart j inside) (loaded.payloadApart j inside)

end Discv5.IDVerify.RISCV64
