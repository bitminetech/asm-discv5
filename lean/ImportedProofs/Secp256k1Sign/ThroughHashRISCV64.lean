import ImportedProofs.Secp256k1Sign.CallerImageRISCV64
import ImportedProofs.Secp256k1Sign.ComposeRISCV64
import Proofs.Discv5IDVerifyRISCV64HashCopyLoader
import Proofs.Discv5IDVerifyRISCV64HashSafety
import ImportedProofs.Secp256k1Sign.ScheduleRISCV64
import Equal.Discv5HashRISCV64

namespace Discv5.IDSign.RISCV64

open Discv5.IDVerify.RISCV64 (peerWindow peerWindow_length HashLoad HashCopyLoader hashLayout
  hashCallView hashCallMemory hashCallMemory_octet hashCallMemory_exec hashCallMemory_write
  hash_call_platform hash_sha_within scopedHashSchedule)
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open AES128GHASH.RV64 (octets)
open Discv5.Copy.RISCV64 (Placement)
open Discv5.Hash.RISCV64 (NativeEntry HashSchedule HashNativeRun HashReturn hashReference wrapperStack wrapperFrame)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerWrite PeerPlatform PeerLocalPath WrapperFetchPermission KeepsEager)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

def hashBodyTick (linked : LinkLayout) (tick : Nat) : Nat :=
  digestArgumentsTick linked tick + (Edge.digest.arguments linked).length + 1

structure HashStage (layout : TranslatedMemory) (ordinary : Addr → Prop) (linked : LinkLayout)
    (entered beforeNative final : RegisterMachine) (initial before after : CPU)
    (argumentPeers : List (Option (PeerWrite layout ordinary))) (callPeer : Option (PeerWrite layout ordinary))
    (schedule : HashSchedule (hashLayout layout (hashEntry linked (Edge.digest.prepare before)))
      ordinary (hashImage linked) (hashCallView layout (hashEntry linked (Edge.digest.prepare before))
        (hashEntry linked (Edge.digest.prepare before)))) :
    Prop where
  run : ∃ ready child events,
    ScheduledLocal layout ordinary linked (linkedAddress linked) beforeNative argumentPeers (Edge.digest.arguments linked)
      (wrapperObservations before (Edge.digest.arguments linked)) ready ∧
    PeerLocalPath layout ordinary ready [callPeer] [(Edge.digest.site linked).instr] child ∧
    HashNativeRun (hashLayout layout (hashEntry linked (Edge.digest.prepare before)))
      ordinary (hashImage linked) (hashCallView layout (hashEntry linked (Edge.digest.prepare before))
        (hashEntry linked (Edge.digest.prepare before))) schedule child events final ∧
    (∀ a ∈ Edge.digest.fetches linked (linkedAddress linked) ++ events, a.Within layout.observed)
  effects : Discv5.Reseed.RISCV64.NativeEffects beforeNative final
  state : StageState layout ordinary entered initial after final
  pc : after.pc = linkedAddress linked + 0x5e#64
  returns : HashReturn (hashEntry linked (Edge.digest.prepare before)) after
    (hashReference (hashEntry linked (Edge.digest.prepare before)))
  gp : after.reg 3 = before.reg 3
  tp : after.reg 4 = before.reg 4
  digest : octets after.mem ((hashEntry linked (Edge.digest.prepare before)).reg 12) 32 = (inputs initial).digest.toList
  frame : ∀ a, hashFrame (linked := linked) before after a

  eager : KeepsEager before.mem after.mem

open Crypto.ARM64.Imported (allPerm_true_iff)
open Discv5.Hash.RISCV64
  (PlatformCopy PrefixGeometry RawDigestLoans WrapperLoaded wrappedAddress stackExtent physicalWritable destination)
open Discv5.Reseed.RISCV64 (SamePermission)

def hashEntryTemplate (initial : CPU) : CPU :=
  ((((initial.put 2 (frameSP initial)).put 10 (frameSP initial + 112#64)).put 11 155#64).put
    12 (frameSP initial + 272#64)).put 13 0#64

structure HashCopyImage (layout : TranslatedMemory) (ordinary : Addr → Prop) (p : Placement)
    (linked : LinkLayout) (entered : RegisterMachine) (initial : CPU) : Prop where
  loaded : HashCopyLoader (hashLayout layout (hashEntryTemplate initial)) ordinary p (hashImage linked)
    entered (hashEntryTemplate initial)
  observed : ∀ i : Fin Discv5.Copy.RISCV64.imageBytes.length,
    layout.observed (destination (hashImage linked) .copy + BitVec.ofNat 64 i.val)
  offSaves : ∀ i : Fin Discv5.Copy.RISCV64.imageBytes.length, ∀ j < 104,
    destination (hashImage linked) .copy + BitVec.ofNat 64 i.val ≠ frameSP initial + BitVec.ofNat 64 j
  offPayload : ∀ i : Fin Discv5.Copy.RISCV64.imageBytes.length, ∀ j < 155,
    destination (hashImage linked) .copy + BitVec.ofNat 64 i.val ≠ frameSP initial + 112#64 + BitVec.ofNat 64 j

structure HashImageLoan (layout : TranslatedMemory) (linked : LinkLayout) (initial : CPU) : Prop where
  loaded : WrapperLoaded (hashImage linked) (wrappedAddress (hashImage linked)) initial.mem
  fetch : initial.mem.canExec (wrappedAddress (hashImage linked)) 104 = true
  observed : ∀ i < (Discv5.Hash.RISCV64.image (hashImage linked)).length,
    layout.observed (wrappedAddress (hashImage linked) + BitVec.ofNat 64 i)
  offSaves : ∀ i < (Discv5.Hash.RISCV64.image (hashImage linked)).length, ∀ j < 104,
    wrappedAddress (hashImage linked) + BitVec.ofNat 64 i ≠ frameSP initial + BitVec.ofNat 64 j
  offPayload : ∀ i < (Discv5.Hash.RISCV64.image (hashImage linked)).length, ∀ j < 155,
    wrappedAddress (hashImage linked) + BitVec.ofNat 64 i ≠ frameSP initial + 112 + BitVec.ofNat 64 j
  stack : 928 ≤ (frameSP initial).toNat
  aligned : (frameSP initial).toNat % 16 = 0
  writable : initial.mem.canWrite (frameSP initial - 448#64) 448 = true
  output : ∀ i : Fin 32, layout.observed (frameSP initial + 272 + BitVec.ofNat 64 i.val)

private theorem hash_copy_admission {layout : TranslatedMemory} {ordinary : Addr → Prop} {p : Placement}
    {linked : LinkLayout} {entered : RegisterMachine} {initial child : CPU}
    (copy : HashCopyImage layout ordinary p linked entered initial)
    (sp : (hashEntryTemplate initial).reg 2 = child.reg 2)
    (src : (hashEntryTemplate initial).reg 10 = child.reg 10)
    (len : (hashEntryTemplate initial).reg 11 = child.reg 11)
    (dst : (hashEntryTemplate initial).reg 12 = child.reg 12)
    (selector : (hashEntryTemplate initial).reg 13 = child.reg 13)
    (retained : ∀ i : Fin Discv5.Copy.RISCV64.imageBytes.length,
      child.mem.read8 (destination (hashImage linked) .copy + BitVec.ofNat 64 i.val) =
        initial.mem.read8 (destination (hashImage linked) .copy + BitVec.ofNat 64 i.val))
    (native : RegisterMachine) (stable : SystemRegistersAgree entered native) (ram : RAMFrame ordinary entered native) :
    PlatformCopy (hashLayout layout child) ordinary p (hashImage linked) (hashCallView layout child child) native := by
  have sameScope : hashLayout layout (hashEntryTemplate initial) = hashLayout layout child := by
    unfold hashLayout physicalWritable stackExtent
    rw [sp, dst, selector]
  have loaded : HashCopyLoader (hashLayout layout child) ordinary p (hashImage linked) entered
      (hashEntryTemplate initial) := sameScope ▸ copy.loaded
  have rebased := loaded.rebase (t := hashCallView layout child child) sp src len
    (fun i => (hashCallMemory_octet layout child child.mem _).trans (retained i))
  exact HashCopyLoader.admit rebased stable ram

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 1000000 in
private theorem hash_copy_from_loader {layout : TranslatedMemory} {ordinary : Addr → Prop} {p : Placement}
    {entered m beforeNative : RegisterMachine} {initial domain challenge current before : CPU} {linked : LinkLayout}
    {copyPeers : ∀ copy, CopyPeers layout ordinary linked copy}
    {prefixPeers : List (Option (PeerWrite layout ordinary))}
    (previous : CopyPrefix layout ordinary entered initial linked copyPeers prefixPeers .destination m current)
    (lastCopy : CopyStage layout ordinary entered initial linked .destination (copyPeers .destination)
      m beforeNative current before)
    (copies : CopySequence initial domain challenge current before)
    (copy : HashCopyImage layout ordinary p linked entered initial) :
    let child := hashEntry linked (Edge.digest.prepare before)
    ∀ native, SystemRegistersAgree entered native → RAMFrame ordinary entered native →
      PlatformCopy (hashLayout layout child) ordinary p (hashImage linked) (hashCallView layout child child) native := by
  let child := hashEntry linked (Edge.digest.prepare before)
  have args := hash_arguments_from_copies copies linked
  have sp : child.reg 2 = frameSP initial := hash_child_stack copies
  have mem : child.mem = before.mem := args.2.2.2.2
  let template := hashEntryTemplate initial
  have templateSP : template.reg 2 = child.reg 2 := by
    refine Eq.trans ?_ sp.symm
    simp (config := {decide := true}) [template, hashEntryTemplate, CPU.put, CPU.reg]
  have templateSource : template.reg 10 = child.reg 10 := by
    refine Eq.trans ?_ args.1.symm
    simp (config := {decide := true}) [template, hashEntryTemplate, CPU.put, CPU.reg]
  have templateCount : template.reg 11 = child.reg 11 := by
    refine Eq.trans ?_ args.2.1.symm
    simp (config := {decide := true}) [template, hashEntryTemplate, CPU.put, CPU.reg]
  have templateTarget : template.reg 12 = child.reg 12 := by
    refine Eq.trans ?_ args.2.2.1.symm
    simp (config := {decide := true}) [template, hashEntryTemplate, CPU.put, CPU.reg]
  have templateSelector : template.reg 13 = child.reg 13 := by
    refine Eq.trans ?_ args.2.2.2.1.symm
    simp (config := {decide := true}) [template, hashEntryTemplate, CPU.put, CPU.reg]
  apply hash_copy_admission copy templateSP templateSource templateCount templateTarget templateSelector
  intro i
  rw [mem]
  exact previous.destination_byte lastCopy _ (copy.observed i) (copy.offSaves i) (copy.offPayload i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 25000 in
theorem hash_load_after_copies {layout : TranslatedMemory} {ordinary : Addr → Prop} {p : Placement}
    {entered m beforeNative : RegisterMachine} {initial domain challenge current before : CPU} {linked : LinkLayout}
    {copyPeers : ∀ copy, CopyPeers layout ordinary linked copy}
    {prefixPeers : List (Option (PeerWrite layout ordinary))}
    (previous : CopyPrefix layout ordinary entered initial linked copyPeers prefixPeers .destination m current)
    (lastCopy : CopyStage layout ordinary entered initial linked .destination (copyPeers .destination)
      m beforeNative current before)
    (copies : CopySequence initial domain challenge current before)
    (loader : HashImageLoan layout linked initial)
    (platform : PeerPlatform layout ordinary entered initial)
    (copy : HashCopyImage layout ordinary p linked entered initial)
    (digest : let child := hashEntry linked (Edge.digest.prepare before)
      ∀ native, RawDigestLoans (hashLayout layout child) ordinary (hashImage linked) (hashCallView layout child child) native) :
    let child := hashEntry linked (Edge.digest.prepare before)
    HashLoad layout ordinary p (hashImage linked) entered (hashCallView layout child initial)
      (hashCallView layout child child) := by
  let child := hashEntry linked (Edge.digest.prepare before)
  have args := hash_arguments_from_copies copies linked
  have sp : child.reg 2 = frameSP initial := hash_child_stack copies
  have mem : child.mem = before.mem := args.2.2.2.2
  have perms : SamePermission initial child := by
    intro a
    rw [mem]
    exact lastCopy.after.permissions a
  have frame : wrapperFrame child = frameSP initial - 448#64 := by
    unfold wrapperFrame
    rw [sp]
  have writeRaw : child.mem.canWrite (wrapperFrame child) 448 = true := by
    rw [frame]
    apply (allPerm_true_iff child.mem (fun p => p.w && !p.x) _ _).mpr
    intro i hi
    rw [← perms]
    exact (allPerm_true_iff initial.mem (fun p => p.w && !p.x) _ _).mp loader.writable i hi
  have stackBound : stackExtent child ≤ (child.reg 2).toNat := by
    rw [stackExtent, show child.reg 13 = 0 from args.2.2.2.1, if_pos rfl, sp]
    exact loader.stack
  have setup : before.pc = linkedAddress linked + BitVec.ofNat 64 Edge.digest.setupOffset := lastCopy.pc
  have branchPC := Edge.digest.prepared_pc linked (linkedAddress linked) before setup
  have branchOffset : BitVec.ofNat 64 (Edge.digest.site linked).offset = 0x5a#64 := by cases linked <;> rfl
  rw [branchOffset] at branchPC
  obtain ⟨pc, link⟩ := hash_link linked (Edge.digest.prepare before) branchPC
  have writeAccess : (hashCallView layout child child).mem.canWrite (wrapperFrame child) 448 = true := by
    apply hashCallMemory_write.mpr
    refine ⟨writeRaw, ?_⟩
    intro i hi
    have selected : child.reg 13 = 0 := args.2.2.2.1
    apply Or.inl
    rw [stackExtent, if_pos selected]
    refine ⟨480 + i, by omega, ?_⟩
    have address (sp : Addr) :
        sp - 928#64 + BitVec.ofNat 64 (480 + i) = sp - 448#64 + BitVec.ofNat 64 i := by
      rw [show 928#64 = 448#64 + 480#64 from rfl, ← BitVec.sub_sub, BitVec.ofNat_add,
        ← BitVec.add_assoc, BitVec.sub_add_cancel]
    exact congrArg layout.backing (address (child.reg 2))
  have copyEntry := hash_copy_from_loader previous lastCopy copies copy
  refine ⟨⟨?_, ?_, writeAccess⟩, stackBound, ?_, ?_, pc, ?_, ?_,
    hash_call_platform platform, copyEntry, digest, ?_⟩
  · change 448 ≤ (child.reg 2).toNat
    rw [sp]
    have room := loader.stack
    omega
  · change (child.reg 2).toNat % 16 = 0
    rw [sp]
    exact loader.aligned
  · change (child.reg 11).toNat ≤ 304
    rw [show child.reg 11 = 155 from args.2.1]
    decide
  · change (child.reg 1).toNat % 2 = 0
    rw [show child.reg 1 = _ from link]
    cases linked <;> decide
  · intro i inside
    change (hashCallMemory layout child child.mem).read8 _ = _
    rw [hashCallMemory_octet, mem, previous.destination_byte lastCopy _ (loader.observed i inside)
      (loader.offSaves i inside) (loader.offPayload i inside)]
    exact loader.loaded i inside
  · change (hashCallMemory layout child child.mem).canExec _ _ = true
    rw [hashCallMemory_exec]
    apply (allPerm_true_iff child.mem (·.x) _ _).mpr
    intro i hi
    rw [← perms]
    exact (allPerm_true_iff initial.mem (·.x) _ _).mp loader.fetch i hi
  · intro i
    change layout.observed (child.reg 12 + BitVec.ofNat 64 i.val)
    rw [show child.reg 12 = _ from args.2.2.1]
    exact loader.output i

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem hash_stage_after_copies {layout : TranslatedMemory} {ordinary : Addr → Prop} {p : Placement}
    {entered m beforeNative : RegisterMachine} {initial domain challenge current before : CPU} {linked : LinkLayout}
    {peers : ∀ copy, CopyPeers layout ordinary linked copy}
    {prefixPeers : List (Option (PeerWrite layout ordinary))}
    (platform : PeerPlatform layout ordinary entered initial)
    (previous : CopyPrefix layout ordinary entered initial linked peers prefixPeers .destination m current)
    (lastCopy : CopyStage layout ordinary entered initial linked .destination
      (peers .destination) m beforeNative current before)
    (copies : CopiedPreimage initial domain challenge current before layout.observed)
    (caller : CallerCode layout linked initial)
    (domainLoaded : octets initial.mem (initial.pc - 368) 27 = "discovery v5 identity proof".toUTF8.data.toList)
    (payload : ∀ i < 155, layout.observed (frameSP initial + 112 + BitVec.ofNat 64 i))
    (source : ∀ a, preimageInputs initial a → layout.observed a)
    (offSaves : ∀ a, preimageInputs initial a → ∀ i < 104, a ≠ frameSP initial + BitVec.ofNat 64 i)
    (offPayload : ∀ a, preimageInputs initial a → ∀ i < 155, a ≠ frameSP initial + 112 + BitVec.ofNat 64 i)
    (output : ∀ i : Fin 32, layout.observed (frameSP initial + 272 + BitVec.ofNat 64 i.val))
    (loader : HashImageLoan layout linked initial)
    (copy : HashCopyImage layout ordinary p linked entered initial)
    (digestLoan : let child := hashEntry linked (Edge.digest.prepare before)
      ∀ native, RawDigestLoans (hashLayout layout child) ordinary (hashImage linked) (hashCallView layout child child) native)
    (arguments : List (Option (PeerWrite layout ordinary)))
    (argumentCount : arguments.length = (Edge.digest.arguments linked).length)
    (call : Option (PeerWrite layout ordinary))
    (schedule : let child := hashEntry linked (Edge.digest.prepare before)
      HashSchedule (hashLayout layout child) ordinary (hashImage linked) (hashCallView layout child child)) :
    ∃ final after, HashStage layout ordinary linked entered beforeNative final initial before after
      arguments call schedule := by
  have readyPC : before.pc = linkedAddress linked + BitVec.ofNat 64 Edge.digest.setupOffset := lastCopy.pc
  have fetch := previous.destination_code lastCopy caller
  obtain ⟨preimage, sha⟩ := copied_preimage copies.sequence linked domainLoaded payload source offSaves offPayload
    copies.domainCopy copies.challengeCopy copies.ephemeralCopy copies.destinationCopy
  have observed (i : Fin 32) : layout.observed
      ((hashEntry linked (Edge.digest.prepare before)).reg 12 + BitVec.ofNat 64 i.val) := by
    rw [(hash_arguments_from_copies copies.sequence linked).2.2.1]
    exact output i
  have loaded := hash_load_after_copies previous lastCopy copies.sequence loader platform copy digestLoan
  obtain ⟨ready, child, final, events, after, args, branch, branchSeen, branchEffects, run, projection, system, ram, rights, pc, returned,
    gp, tp, digest, frame, eager⟩ :=
    hash_from_parent linked platform lastCopy.after.view lastCopy.after.system lastCopy.after.permissions
      lastCopy.after.frame readyPC (fun i h => fetch i (edge_sites .digest linked i h))
      loaded sha preimage observed arguments argumentCount call schedule
  have values := hash_arguments_from_copies copies.sequence linked
  have stack := hash_child_stack (linked := linked) copies.sequence
  have hashSeen := hash_sha_within run values.2.2.2.1
    (fun i hi => loader.observed i (by
      have size : (Discv5.Hash.RISCV64.image (hashImage linked)).length = 102 := by
        cases linked <;> decide +kernel
      omega))
    copy.loaded.codeObserved
    (fun i hi => by
      change i < ((hashEntry linked (Edge.digest.prepare before)).reg 11).toNat at hi
      rw [values.2.1] at hi
      change layout.observed ((hashEntry linked (Edge.digest.prepare before)).reg 10 + BitVec.ofNat 64 i)
      rw [values.1]
      exact payload i hi)
    (fun i hi => by
      let child := hashEntry linked (Edge.digest.prepare before)
      change i < (child.reg 11).toNat at hi
      change layout.observed (wrapperFrame child + 136#64 + BitVec.ofNat 64 i)
      have sp : wrapperFrame child = wrapperFrame (hashEntryTemplate initial) := by
        unfold wrapperFrame
        rw [stack]
        simp (config := {decide := true}) [hashEntryTemplate, CPU.put, CPU.reg]
      rw [sp]
      apply copy.loaded.targetObserved
      apply Discv5.RISCV64.LinkedFetch.offset_in_region copy.loaded.targetFit
      change i < ((hashEntryTemplate initial).reg 11).toNat
      rw [show (hashEntryTemplate initial).reg 11 = 155#64 by
        simp (config := {decide := true}) [hashEntryTemplate, CPU.put, CPU.reg]]
      change i < ((hashEntry linked (Edge.digest.prepare before)).reg 11).toNat at hi
      rwa [values.2.1] at hi)
  have seen : ∀ a ∈ Edge.digest.fetches linked (linkedAddress linked) ++ events,
      a.Within layout.observed := by
    intro a member
    rcases List.mem_append.mp member with jump | body
    · exact branchSeen a jump
    · exact hashSeen a body
  exact ⟨final, after, ⟨⟨ready, child, events, args, branch, run, seen⟩,
    (args.nativeEffects.trans branchEffects).trans
      (_root_.RISCV64.discv5_hash.equal.effects.2 _ _ _ _ _ _ _ _ run), ⟨projection, system, rights, ram⟩,
    pc, returned, gp, tp, digest, frame, eager⟩⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
theorem hash_after_copies {layout : TranslatedMemory} {ordinary : Addr → Prop} {p : Placement}
    {entered m beforeNative : RegisterMachine} {initial domain challenge current before : CPU} {linked : LinkLayout}
    (env : Nat → Option (PeerWrite layout ordinary)) (tick : Nat)
    (platform : PeerPlatform layout ordinary entered initial)
    (previous : CopyPrefix layout ordinary entered initial linked (fun copy => copy.peersAt linked env tick)
      (peerWindow env tick (entryPrefix linked).length) .destination m current)
    (lastCopy : CopyStage layout ordinary entered initial linked .destination
      (CopyEdge.destination.peersAt linked env tick) m beforeNative current before)
    (copies : CopiedPreimage initial domain challenge current before layout.observed)
    (caller : CallerCode layout linked initial)
    (domainLoaded : octets initial.mem (initial.pc - 368) 27 = "discovery v5 identity proof".toUTF8.data.toList)
    (payload : ∀ i < 155, layout.observed (frameSP initial + 112 + BitVec.ofNat 64 i))
    (source : ∀ a, preimageInputs initial a → layout.observed a)
    (offSaves : ∀ a, preimageInputs initial a → ∀ i < 104, a ≠ frameSP initial + BitVec.ofNat 64 i)
    (offPayload : ∀ a, preimageInputs initial a → ∀ i < 155, a ≠ frameSP initial + 112 + BitVec.ofNat 64 i)
    (output : ∀ i : Fin 32, layout.observed (frameSP initial + 272 + BitVec.ofNat 64 i.val))
    (loader : HashImageLoan layout linked initial)
    (copy : HashCopyImage layout ordinary p linked entered initial)
    (digestLoan : let child := hashEntry linked (Edge.digest.prepare before)
      ∀ native, RawDigestLoans (hashLayout layout child) ordinary (hashImage linked) (hashCallView layout child child) native) :
    let argsTick := digestArgumentsTick linked tick
    let argsCount := (Edge.digest.arguments linked).length
    let child := hashEntry linked (Edge.digest.prepare before)
    ∃ final after, HashStage layout ordinary linked entered beforeNative final initial before after
      (peerWindow env argsTick argsCount) (env (argsTick + argsCount))
      (scopedHashSchedule (hashImage linked) child env (hashBodyTick linked tick)) := by
  let argsTick := digestArgumentsTick linked tick
  let argsCount := (Edge.digest.arguments linked).length
  let child := hashEntry linked (Edge.digest.prepare before)
  exact hash_stage_after_copies platform previous lastCopy copies caller domainLoaded payload source
    offSaves offPayload output loader copy digestLoan
    (peerWindow env argsTick argsCount) (peerWindow_length ..) (env (argsTick + argsCount))
    (scopedHashSchedule (hashImage linked) child env (hashBodyTick linked tick))

end Discv5.IDSign.RISCV64
