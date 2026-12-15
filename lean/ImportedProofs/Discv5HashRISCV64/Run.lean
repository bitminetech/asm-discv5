import ImportedProofs.Discv5HashRISCV64.CompleteSetup

namespace Discv5.Hash.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Copy.RISCV64 (Placement)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)
set_option maxHeartbeats 1800000
set_option maxRecDepth 1000000

structure HashSchedule (layout : TranslatedMemory) (ordinary : Addr → Prop)
    (linked : LinkedImage) (initial : CPU) where
  setup : SetupSchedule layout ordinary linked initial
  sha : List (Option (PeerWrite layout ordinary))
  shaLength : sha.length = callSteps (hashMessage initial).bytes.size
  keccak : Nat → Option (PeerWrite layout ordinary)
  finish : TailSchedule layout ordinary linked

structure DigestLoans (layout : TranslatedMemory) (ordinary : Addr → Prop)
    (linked : LinkedImage) (initial : CPU) (hashNativeEntry : RegisterMachine) : Prop where
  sha : initial.reg 13 = 0 → ∀ child, DigestReady linked initial child →
    SHAAccess (destination linked .sha) child ∧ OuterLive linked initial child (shaFootprint child)
  keccak : initial.reg 13 ≠ 0 → ∀ child native, ∀ ready : DigestReady linked initial child,
    VirtualState layout native child →
    SystemRegistersAgree hashNativeEntry native → RAMFrame ordinary hashNativeEntry native →
    ∃ authority, ∃ access : KeccakAccess (destination linked .keccak) initial child authority,
      let k := access.caller ready.message
      PeerPlatform layout ordinary native k.view ∧ OuterLive linked initial child (keccakFootprint k)

def hashReference (initial : CPU) : Nat × Crypto.Reference.Digest :=
  if initial.reg 13 = 0 then Crypto.Reference.sha256 (hashMessage initial)
  else Crypto.Reference.keccak256 (hashMessage initial)

inductive DigestTrace (layout : TranslatedMemory) (ordinary : Addr → Prop)
    (linked : LinkedImage) (initial : CPU) (schedule : HashSchedule layout ordinary linked initial) :
    CPU → ChildFootprint → RegisterMachine → CPU → List Access → RegisterMachine → Prop where
  | sha {child raw m final asts}
    (selected : initial.reg 13 = 0)
    (entry : CallerEntry (destination linked .sha) child (hashMessage initial) 328)
    (ran : ObservedPeerSHAPath layout ordinary (destination linked .sha) m schedule.sha asts
      (publicSHAObserve child (hashMessage initial).bytes.size) final)
    (cost : asts.length = schedule.sha.length) :
    DigestTrace layout ordinary linked initial schedule child (shaFootprint child) m raw (publicSHAObserve child (hashMessage initial).bytes.size) final
  | keccak {m final raw} {events} (k : KeccakVirtualCall (destination linked .keccak))
    (selected : initial.reg 13 ≠ 0) (message : k.message = hashMessage initial)
    (ran : VirtualKeccakTrace layout (identitySchedule k.memory.scope.protected) schedule.keccak 0 k.code.length m k.view events final raw)
    (cost : events.length ≤ 2 * k.code.length)
    (observed : events = Crypto.Keccak256.RISCV64.observations k.code k.view)
    (allowed : ∀ e ∈ events, Crypto.Baseline.CallAccess k.memory.scope (memoryEvent e))
    (entryView : VirtualState layout m k.cpu)
    (kept : ∀ r ∈ Crypto.Keccak256.RISCV64.savedRegisters, raw.reg r = k.cpu.reg r) :
    DigestTrace layout ordinary linked initial schedule k.cpu (keccakFootprint k) m (restorePermissions k raw) (events.flatMap nativeObservation) final

theorem digest_run {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {linked : LinkedImage} {initial child : CPU} {entered native : RegisterMachine}
    (platform : PeerPlatform layout ordinary entered initial)
    (loans : DigestLoans layout ordinary linked initial entered) (count : (initial.reg 11).toNat ≤ 304)
    (ready : DigestReady linked initial child) (view : VirtualState layout native child)
    (sys : SystemRegistersAgree entered native) (frame : RAMFrame ordinary entered native)
    (schedule : HashSchedule layout ordinary linked initial) :
    ∃ final raw footprint events, DigestTrace layout ordinary linked initial schedule child footprint native raw events final ∧
      VirtualState layout final raw ∧ ChildResult child raw footprint (hashReference initial) ∧
      OuterLive linked initial child footprint ∧ SystemRegistersAgree entered final ∧ RAMFrame ordinary entered final := by
  by_cases sha : initial.reg 13 = 0
  · obtain ⟨access,live⟩ := loans.sha sha child ready
    have entry := SHAAccess.caller access count ready.message
    obtain ⟨final,raw,asts,trace,cost,mapped,answer,stable,framed⟩ :=
      sha_child_run entry access.fetchTail platform sys
        ready.permissions frame view schedule.sha schedule.shaLength
    refine ⟨final,raw,shaFootprint child,_,.sha sha entry trace cost,mapped,?_,live,stable,framed⟩
    simpa only [hashReference,if_pos sha] using answer
  · obtain ⟨authority,access,platform,live⟩ := loans.keccak sha child native ready view sys frame
    let k := access.caller ready.message
    obtain ⟨final,raw,events,trace,cost,observed,allowed,kept,mapped,answer,stable,framed⟩ :=
      keccak_child_run k platform schedule.keccak view
    refine ⟨final,restorePermissions k raw,keccakFootprint k,events.flatMap nativeObservation,
      .keccak k sha rfl trace cost observed allowed view kept,mapped,?_,live,sys.trans stable,frame.trans framed⟩
    simpa only [hashReference,if_neg sha] using answer

theorem complete_hash_run {linked : LinkedImage} {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {initial : CPU} {m : RegisterMachine} {p : Placement}
    (geometry : PrefixGeometry initial) (code : WrapperLoaded linked (wrappedAddress linked) initial.mem)
    (executable : initial.mem.canExec (wrappedAddress linked) 104 = true)
    (pc : initial.pc = wrappedAddress linked) (count : (initial.reg 11).toNat ≤ 304)
    (returnEven : (initial.reg 1).toNat % 2 = 0)
    (platform : PeerPlatform layout ordinary m initial) (view : VirtualState layout m initial)
    (copyPlatform : PlatformCopy layout ordinary p linked initial m)
    (loans : DigestLoans layout ordinary linked initial m)
    (schedule : HashSchedule layout ordinary linked initial) :
    let kind := digestKind (initial.reg 13)
    ∃ beforeDigest afterDigest final child raw footprint events,
      SetupTrace layout ordinary linked initial schedule.setup m beforeDigest ∧
      DigestTrace layout ordinary linked initial schedule child footprint beforeDigest raw events afterDigest ∧
      DigestReady linked initial child ∧
      ReturnedSchedule layout ordinary linked kind initial schedule.finish afterDigest final ∧
      VirtualState layout final (restored linked (restoreEntrance kind raw)) ∧
      SystemRegistersAgree m final ∧ RAMFrame ordinary m final ∧
      HashReturn initial (restored linked (restoreEntrance kind raw)) (hashReference initial) ∧
      (∀ a, ¬(wrapperStack initial).Contains a → ¬footprint.stack.Contains a → ¬footprint.output.Contains a →
        (restored linked (restoreEntrance kind raw)).mem.read8 a = initial.mem.read8 a) := by
  obtain ⟨beforeDigest,child,setup,childView,sys,frame,ready⟩ :=
    hash_setup geometry code executable pc platform view copyPlatform schedule.setup
  obtain ⟨afterDigest,raw,footprint,events,digest,afterView,answer,live,stable,framed⟩ :=
    digest_run platform loans count ready childView sys frame schedule
  have branch : digestKind (initial.reg 13) = .sha ∨ digestKind (initial.reg 13) = .keccak := by
    unfold digestKind
    split
    · exact .inl rfl
    · exact .inr rfl
  obtain ⟨final,finish,mapped,lastSys,lastFrame,result,keeps⟩ :=
    finish_hash branch platform afterView stable framed ready.permissions executable geometry returnEven
      ready.link ready.stack ready.output live answer schedule.finish
  refine ⟨beforeDigest,afterDigest,final,child,raw,footprint,events,setup,digest,ready,finish,mapped,lastSys,lastFrame,result,?_⟩
  intro a stay offStack offDigest
  exact (Crypto.ARM64.Imported.read8_of_cell _ (keeps a offStack offDigest)).trans (ready.frame a stay)

#print axioms complete_hash_run

end Discv5.Hash.RISCV64
