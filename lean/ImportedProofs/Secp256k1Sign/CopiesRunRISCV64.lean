import ImportedProofs.Secp256k1Sign.CopyRunRISCV64
import ImportedProofs.Secp256k1Sign.CopyFrameRISCV64

namespace Discv5.IDSign.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Copy.RISCV64 (Placement Entry Call input codeRegion publicTrace)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerWrite PeerPlatform PeerLocalPath
  SamePermission ScheduledCopyPath applyHistory WrapperFetchPermission KeepsEager step_eager)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

structure StageState (layout : TranslatedMemory) (ordinary : Addr → Prop)
    (entered : RegisterMachine) (initial s : CPU) (m : RegisterMachine) : Prop where
  view : VirtualState layout m s
  system : SystemRegistersAgree entered m
  permissions : SamePermission initial s
  frame : RAMFrame ordinary entered m

structure CopyPeers (layout : TranslatedMemory) (ordinary : Addr → Prop)
    (linked : LinkLayout) (copy : CopyEdge) where
  arguments : List (Option (PeerWrite layout ordinary))
  argumentLength : arguments.length = (copy.edge.arguments linked).length
  branch : Option (PeerWrite layout ordinary)
  body : List (Option (PeerWrite layout ordinary))
  bodyLength : body.length = 7 * copy.size + 2

structure CopyGrants (layout : TranslatedMemory) (ordinary : Addr → Prop) (p : Placement)
    (entered : RegisterMachine) (linked : LinkLayout) (copy : CopyEdge) (s : CPU) (backing : Addr) : Prop where
  code : ∀ site ∈ copy.edge.site linked :: copy.edge.arguments linked,
    let addr := linkedAddress linked + BitVec.ofNat 64 site.offset
    addr.toNat % 2 = 0 ∧ WrapperFetchPermission {s with pc := addr} ∧
      instructionBits s.mem addr = site.encoding.fetchResult
  admitted : ∀ native, VirtualState layout native
    (copy.edge.entryState linked (linkedAddress linked) (copy.edge.prepare s)) →
      SystemRegistersAgree entered native → RAMFrame ordinary entered native →
      Entry p (copy.address linked (linkedAddress linked)) native
  owned : layout.StoreSpan (copy.edge.argumentValues s).1 backing copy.size
  fetchObserved : ∀ a, (codeRegion (copy.address linked (linkedAddress linked))).Contains a → layout.observed a
  sourceObserved : ∀ native, VirtualState layout native
    (copy.edge.entryState linked (linkedAddress linked) (copy.edge.prepare s)) →
      ∀ a, (input native).Contains a → layout.observed a
  readObserved : ∀ i < copy.size, layout.observed ((copy.edge.argumentValues s).2.1 + BitVec.ofNat 64 i)

structure CopyStage (layout : TranslatedMemory) (ordinary : Addr → Prop)
    (entered : RegisterMachine) (initial : CPU) (linked : LinkLayout) (copy : CopyEdge)
    (peers : CopyPeers layout ordinary linked copy) (m final : RegisterMachine) (s out : CPU) : Prop where
  native : ∃ ready child serial events,
    let base := linkedAddress linked
    ScheduledLocal layout ordinary linked base m peers.arguments (copy.edge.arguments linked)
      (wrapperObservations s (copy.edge.arguments linked)) ready ∧
    PeerLocalPath layout ordinary ready [peers.branch] [(copy.edge.site linked).instr] child ∧
    Call (copy.address linked base) child serial events ∧
    ScheduledCopyPath layout ordinary (copy.address linked base) child peers.body events final ∧
    events = publicTrace (copy.address linked base) copy.size
      (copy.edge.argumentValues s).1 (copy.edge.argumentValues s).2.1 ∧
    (∀ a ∈ copy.edge.fetches linked base ++ events.flatMap Discv5.Reseed.RISCV64.nativeCopyObservation,
      a.Within layout.observed)
  effects : Discv5.Reseed.RISCV64.NativeEffects m final
  after : StageState layout ordinary entered initial out final
  pc : out.pc = linkedAddress linked + copy.resume
  stack : out.reg 2 = s.reg 2
  registers : CopySaved s out
  cursor : out.reg 10 = (copy.edge.argumentValues s).1 + BitVec.ofNat 64 copy.size
  eager : KeepsEager s.mem out.mem
  payload : PayloadWrite s out layout.observed (copy.edge.argumentValues s).1
    (copy.edge.argumentValues s).2.1 copy.size

inductive CopyPrefix (layout : TranslatedMemory) (ordinary : Addr → Prop) (entered : RegisterMachine)
    (initial : CPU) (linked : LinkLayout) (peers : ∀ copy, CopyPeers layout ordinary linked copy)
    (prefixPeers : List (Option (PeerWrite layout ordinary))) : CopyEdge → RegisterMachine → CPU → Prop where
  | start {m} :
      ScheduledLocal layout ordinary linked (linkedAddress linked) entered prefixPeers (entryPrefix linked)
        (wrapperObservations initial (entryPrefix linked)) m →
      CopyPrefix layout ordinary entered initial linked peers prefixPeers .domain m (entryState initial)
  | challenge {m out s} :
      CopyPrefix layout ordinary entered initial linked peers prefixPeers .domain m (entryState initial) →
      CopyStage layout ordinary entered initial linked .domain (peers .domain) m out (entryState initial) s →
      CopyPrefix layout ordinary entered initial linked peers prefixPeers .challenge out s
  | ephemeral {m out s t} :
      CopyPrefix layout ordinary entered initial linked peers prefixPeers .challenge m s →
      CopyStage layout ordinary entered initial linked .challenge (peers .challenge) m out s t →
      CopyPrefix layout ordinary entered initial linked peers prefixPeers .ephemeral out t
  | destination {m out s t} :
      CopyPrefix layout ordinary entered initial linked peers prefixPeers .ephemeral m s →
      CopyStage layout ordinary entered initial linked .ephemeral (peers .ephemeral) m out s t →
      CopyPrefix layout ordinary entered initial linked peers prefixPeers .destination out t


theorem CopyPrefix.eager {layout : TranslatedMemory} {ordinary : Addr → Prop} {entered : RegisterMachine}
    {initial current : CPU} {linked : LinkLayout} {copy : CopyEdge} {m : RegisterMachine}
    {peers : ∀ copy, CopyPeers layout ordinary linked copy} {prefixPeers : List (Option (PeerWrite layout ordinary))}
    (ran : CopyPrefix layout ordinary entered initial linked peers prefixPeers copy m current) :
    KeepsEager initial.mem current.mem := by
  induction ran with
  | start scheduled =>
    clear scheduled
    unfold entryState
    generalize prefixOps = ops
    induction ops generalizing initial with
    | nil => exact fun _ ready => ready
    | cons op tail ih => exact (step_eager op initial).trans (ih (initial := op.step initial))
  | challenge _ stage ih => exact ih.trans stage.eager
  | ephemeral _ stage ih => exact ih.trans stage.eager
  | destination _ stage ih => exact ih.trans stage.eager

private theorem perform_copy {layout : TranslatedMemory} {ordinary : Addr → Prop} {p : Placement}
    {entered m : RegisterMachine} {initial s : CPU} {linked : LinkLayout} {copy : CopyEdge} {backing : Addr}
    (platform : PeerPlatform layout ordinary entered initial)
    (state : StageState layout ordinary entered initial s m)
    (pc : s.pc = linkedAddress linked + BitVec.ofNat 64 copy.edge.setupOffset)
    (grants : CopyGrants layout ordinary p entered linked copy s backing)
    (mapping : ∀ a, p.physical a = layout.backing a) (ordinaryRAM : ∀ a, ordinary a → p.ordinary a)
    (peers : CopyPeers layout ordinary linked copy) :
    ∃ final out, CopyStage layout ordinary entered initial linked copy peers m final s out := by
  obtain ⟨ready, child, serial, events, out, setup, branch, branchEffects, call, path, view, rights, eager, system, frame, returned,
    stack, registers, cursor, trace, payload, seen⟩ :=
    copy.run_from_parent linked platform state.view state.system state.permissions state.frame pc grants.code
      grants.admitted grants.owned mapping ordinaryRAM grants.fetchObserved grants.sourceObserved grants.readObserved
      peers.arguments peers.argumentLength peers.branch peers.body peers.bodyLength
  exact ⟨applyHistory peers.body.reverse serial, out, ⟨ready, child, serial, events, setup, branch, call, path, trace, seen⟩,
    (setup.nativeEffects.trans branchEffects).trans path.nativeEffects, ⟨view, system, rights, frame⟩, returned, stack, registers, cursor, eager, payload⟩

private theorem keeps_permission {linked : LinkLayout} {base : Addr}
    {s out : CPU} {block} (path : LogicalLocalPath linked base s block out) : SamePermission s out := by
  induction path with
  | nil => exact fun _ => rfl
  | cons _ _ ih =>
    exact fun p => (Discv5.Reseed.RISCV64.step_keeps_permissions _ _ p).trans (ih p)


set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem copies_from_entry {layout : TranslatedMemory} {ordinary : Addr → Prop} {p : Placement}
    {entered : RegisterMachine} {initial : CPU} {linked : LinkLayout}
    (platform : PeerPlatform layout ordinary entered initial)
    (entry : VirtualState layout entered initial) (basePC : initial.pc = linkedAddress linked)
    (mapping : ∀ a, p.physical a = layout.backing a) (ordinaryRAM : ∀ a, ordinary a → p.ordinary a)
    (prefixGrants : FetchForBlock initial (entryPrefix linked))
    (prefixPeers : List (Option (PeerWrite layout ordinary)))
    (prefixTicks : prefixPeers.length = (entryPrefix linked).length)
    (peers : ∀ copy, CopyPeers layout ordinary linked copy)
    (openCopy : ∀ copy s m, CopyPrefix layout ordinary entered initial linked peers prefixPeers copy m s →
      StageState layout ordinary entered initial s m →
      s.pc = linkedAddress linked + BitVec.ofNat 64 copy.edge.setupOffset →
      ∃ backing, CopyGrants layout ordinary p entered linked copy s backing) :
    ∃ prefixEnd domainEnd challengeEnd ephemeralEnd destinationEnd domain challenge ephemeral destination,
      ScheduledLocal layout ordinary linked (linkedAddress linked) entered prefixPeers (entryPrefix linked)
        (wrapperObservations initial (entryPrefix linked)) prefixEnd ∧
      CopyStage layout ordinary entered initial linked .domain (peers .domain)
        prefixEnd domainEnd (entryState initial) domain ∧
      CopyStage layout ordinary entered initial linked .challenge (peers .challenge) domainEnd challengeEnd domain challenge ∧
      CopyStage layout ordinary entered initial linked .ephemeral (peers .ephemeral) challengeEnd ephemeralEnd challenge ephemeral ∧
      CopyStage layout ordinary entered initial linked .destination (peers .destination) ephemeralEnd destinationEnd
        ephemeral destination ∧
      CopySequence initial domain challenge ephemeral destination ∧
      PayloadWrite (entryState initial) domain layout.observed (frameSP initial + 112) (initial.pc - 368) 27 ∧
      PayloadWrite domain challenge layout.observed (frameSP initial + 112 + 27) (initial.reg 11) 63 ∧
      PayloadWrite challenge ephemeral layout.observed (frameSP initial + 112 + 90) (initial.reg 12) 33 ∧
      PayloadWrite ephemeral destination layout.observed (frameSP initial + 112 + 123) (initial.reg 13) 32 := by
  let base := linkedAddress linked
  have localEntry := entry_path linked base initial basePC prefixGrants
  obtain ⟨prefixEnd, started, startView, startSys, startFrame⟩ :=
    localEntry.scheduled platform entry (fun _ _ => rfl) (fun _ => rfl) (RAMFrame.refl _ _) prefixPeers prefixTicks
  have start : StageState layout ordinary entered initial (entryState initial) prefixEnd :=
    ⟨startView, startSys, keeps_permission localEntry, startFrame⟩
  have startPC : (entryState initial).pc = base + BitVec.ofNat 64 (CopyEdge.edge .domain).setupOffset := by
    rw [(entry_effect initial).pc, basePC]
    rfl
  have domainPrefix := CopyPrefix.start (peers := peers) started
  obtain ⟨backingDomain, domainGrants⟩ := openCopy .domain _ _ domainPrefix start startPC
  obtain ⟨domainEnd, domain, first⟩ :=
    perform_copy platform start startPC domainGrants mapping ordinaryRAM (peers .domain)
  have challengePrefix := domainPrefix.challenge first
  obtain ⟨backingChallenge, challengeGrants⟩ := openCopy .challenge _ _ challengePrefix first.after first.pc
  obtain ⟨challengeEnd, challenge, second⟩ :=
    perform_copy platform first.after first.pc challengeGrants mapping ordinaryRAM (peers .challenge)
  have ephemeralPrefix := challengePrefix.ephemeral second
  obtain ⟨backingEphemeral, ephemeralGrants⟩ := openCopy .ephemeral _ _ ephemeralPrefix second.after second.pc
  obtain ⟨ephemeralEnd, ephemeral, third⟩ :=
    perform_copy platform second.after second.pc ephemeralGrants mapping ordinaryRAM (peers .ephemeral)
  have destinationPrefix := ephemeralPrefix.destination third
  obtain ⟨backingDestination, destinationGrants⟩ := openCopy .destination _ _ destinationPrefix third.after third.pc
  obtain ⟨destinationEnd, destination, fourth⟩ :=
    perform_copy platform third.after third.pc destinationGrants mapping ordinaryRAM (peers .destination)
  have records : CopySequence initial domain challenge ephemeral destination :=
    ⟨first.cursor, first.registers, first.stack, second.cursor, second.registers, second.stack,
      third.cursor, third.registers, third.stack, fourth.cursor, fourth.registers, fourth.stack⟩
  obtain ⟨a, b, c, d, e, f, g, h, _⟩ := records.arguments
  refine ⟨prefixEnd, domainEnd, challengeEnd, ephemeralEnd, destinationEnd, domain, challenge, ephemeral, destination,
    started, first, second, third, fourth, records, ?_, ?_, ?_, ?_⟩
  · exact a ▸ b ▸ first.payload
  · exact c ▸ d ▸ second.payload
  · exact e ▸ f ▸ third.payload
  · exact g ▸ h ▸ fourth.payload

end Discv5.IDSign.RISCV64
