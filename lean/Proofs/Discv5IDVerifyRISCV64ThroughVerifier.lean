import Proofs.Discv5IDVerifyRISCV64VerifierEntry
import Proofs.Discv5IDVerifyRISCV64TailLoader

namespace Discv5.IDVerify.RISCV64

open Crypto.ARM64.Imported (read8_of_cell)
open Discv5.Hash.RISCV64 (wrapperFrame)
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerWrite PeerPlatform PeerLocalPath SamePermission)
open Discv5.Imported.Secp256k1PointAffine.RISCV64 (UserPeerTrace)
open Discv5.Imported.Secp256k1Verify.RISCV64 (CallableEntry CurveConstants UserResult acceptedBound
  destination fetchRegion)
open Discv5.Imported

def verifyArgumentsTick (linked : LinkLayout) (child : CPU) (tick : Nat) : Nat :=
  hashBodyTick linked tick + hashSHASteps (hashImage linked) child

def verifyBodyTick (linked : LinkLayout) (child : CPU) (tick : Nat) : Nat :=
  verifyArgumentsTick linked child tick + (Edge.verify.arguments linked).length + 1

def tailPeersAt {layout : TranslatedMemory} {ordinary : Addr → Prop}
    (linked : LinkLayout) (env : Nat → Option (PeerWrite layout ordinary))
    (callTick count : Nat) (returned : CPU) : List (Option (PeerWrite layout ordinary)) :=
  peerWindow env (callTick + count) (TailBlock linked returned).length

@[simp] theorem tailPeersAt_length {layout : TranslatedMemory} {ordinary : Addr → Prop}
    (linked : LinkLayout) (env : Nat → Option (PeerWrite layout ordinary))
    (callTick count : Nat) (returned : CPU) :
    (tailPeersAt linked env callTick count returned).length = (TailBlock linked returned).length :=
  peerWindow_length ..

structure VerifyStage (layout : TranslatedMemory) (ordinary : Addr → Prop) (linked : LinkLayout)
    (entered hashedNative final : RegisterMachine) (initial hashed returned : CPU)
    (argumentPeers : List (Option (PeerWrite layout ordinary))) (callPeer : Option (PeerWrite layout ordinary))
    (env : Nat → Option (PeerWrite layout ordinary)) (tailPeers : Nat → CPU → List (Option (PeerWrite layout ordinary))) :
    Prop where
  run : ∃ ready child middle events instructions,
    let entry := verifierEntry linked (linkedAddress linked) (Edge.verify.prepare hashed)
    ScheduledLocal layout ordinary linked (linkedAddress linked) hashedNative argumentPeers (Edge.verify.arguments linked)
      (wrapperObservations hashed (Edge.verify.arguments linked)) ready ∧
    PeerLocalPath layout ordinary ready [callPeer] [(Edge.verify.site linked).instr] child ∧
    UserPeerTrace layout ordinary child ((List.range events.length).map env) events instructions middle ∧
    Discv5.Reseed.RISCV64.NativeEffects ready child ∧
    VerifierReplayContext layout ordinary entered child initial entry ∧
    Discv5.Reseed.RISCV64.VirtualState layout middle returned ∧
    events.length ≤ acceptedBound ∧
    (∀ a ∈ Edge.verify.fetches linked (linkedAddress linked), a.Within layout.observed) ∧
    VerifierObserved layout events ∧
    (∀ step ∈ events, ∀ width, Access.fetch (entry.reg 1) width ∉ step) ∧
    ScheduledLocal layout ordinary linked (linkedAddress linked) middle (tailPeers events.length returned) (TailBlock linked returned)
      (wrapperObservations returned (TailBlock linked returned)) final
  view : Discv5.Reseed.RISCV64.VirtualState layout final (exitState (statusExit returned))
  system : SystemRegistersAgree entered final
  ram : Discv5.RISCV64.LinuxRAM.RAMFrame ordinary entered final
  call : UserResult (verifierEntry linked (linkedAddress linked) (Edge.verify.prepare hashed)) returned
  input : let entry := verifierEntry linked (linkedAddress linked) (Edge.verify.prepare hashed)
    Secp256k1Verify.RISCV64.nativeInput entry =
      Secp256k1Verify.inputOfBytes (inputs initial).publicKey.toList (inputs initial).digest.toList
        (inputs initial).signature.data.toList
  abi : WrapperReturnABI initial (exitState (statusExit returned))
  status : (exitState (statusExit returned)).reg 10 = BitVec.ofNat 64 (status (reference (inputs initial)))
  answer : let entry := verifierEntry linked (linkedAddress linked) (Edge.verify.prepare hashed)
    match reference (inputs initial) with
    | .invalidKey => ∀ p, (destination entry).Contains p →
        (exitState (statusExit returned)).mem.read8 p = hashed.mem.read8 p
    | .checked valid =>
        (exitState (statusExit returned)).mem.read64 (initial.reg 14) = if valid then 1#64 else 0#64
  frame : let entry := verifierEntry linked (linkedAddress linked) (Edge.verify.prepare hashed)
    ∀ p, layout.observed p → ¬(Secp256k1Verify.RISCV64.stack entry).Contains p → ¬(destination entry).Contains p →
      (exitState (statusExit returned)).mem.read8 p = hashed.mem.read8 p

set_option maxRecDepth 25000 in
set_option maxHeartbeats 6000000 in
theorem verifier_after_hash_stage {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {entered m beforeNative hashedNative : RegisterMachine}
    {initial domain challenge current before hashed : CPU} {linked : LinkLayout}
    (env : Nat → Option (PeerWrite layout ordinary)) (tick : Nat)
    (platform : PeerPlatform layout ordinary entered initial)
    (previous : CopyPrefix layout ordinary entered initial linked (fun copy => copy.peersAt linked env tick)
      (peerWindow env tick (entryPrefix linked).length) .destination m current)
    (lastCopy : CopyStage layout ordinary entered initial linked .destination
      (CopyEdge.destination.peersAt linked env tick) m beforeNative current before)
    (copies : CopiedPreimage initial domain challenge current before layout.observed)
    (hash : let child := hashEntry linked (Edge.digest.prepare before)
      HashStage layout ordinary linked entered beforeNative hashedNative initial before hashed
        (peerWindow env (digestArgumentsTick linked tick) (Edge.digest.arguments linked).length)
        (env (digestArgumentsTick linked tick + (Edge.digest.arguments linked).length))
        (scopedHashSchedule (hashImage linked) child env (hashBodyTick linked tick)))
    (caller : CallerCode layout linked initial)
    (wrapperApart : ∀ i < (image linked).length,
      let a := linkedAddress linked + BitVec.ofNat 64 i
      let child := hashEntry linked (Edge.digest.prepare before)
      ¬(Discv5.Hash.RISCV64.wrapperStack child).Contains a ∧
        ¬(Crypto.Baseline.Region.mk (Discv5.Hash.RISCV64.wrapperFrame child - 480) 480).Contains a ∧
        ¬(Crypto.Baseline.Region.mk (child.reg 12) 32).Contains a)
    (visible : ∀ a, verifierInputs initial a → layout.observed a)
    (offSaves : ∀ a, verifierInputs initial a → ∀ i < 104, a ≠ frameSP initial + BitVec.ofNat 64 i)
    (offPayload : ∀ a, verifierInputs initial a → ∀ i < 155, a ≠ frameSP initial + 112 + BitVec.ofNat 64 i)
    (offHash : ∀ a, verifierInputs initial a →
      let child := hashEntry linked (Edge.digest.prepare before)
      ¬(Discv5.Hash.RISCV64.wrapperStack child).Contains a ∧
        ¬(Crypto.Baseline.Region.mk (Discv5.Hash.RISCV64.wrapperFrame child - 480) 480).Contains a ∧
        ¬(Crypto.Baseline.Region.mk (child.reg 12) 32).Contains a)
    (loadedStack : 1936 ≤ (frameSP initial).toNat ∧ (frameSP initial).toNat + 304 ≤ 2^64)
    (saved : ∀ i < 104, layout.observed (frameSP initial + BitVec.ofNat 64 i))
    (returnEven : initial.reg 1 &&& ~~~(1#64) = initial.reg 1)
    (outputApart : ∀ i < 104,
      ¬(destination (verifierEntry linked (linkedAddress linked) (Edge.verify.prepare hashed))).Contains
        (frameSP initial + BitVec.ofNat 64 i))
    (placement : VerifierPlacement linked initial)
    (imageSeparation : VerifierImageSeparation layout linked initial)
    (observed : ∀ a, (verifierBorrow linked initial).protected a → layout.observed a)
    (resident : VerifierResident (linkedAddress linked + Edge.verify.targetOffset linked) initial.mem)
    (execImage : ∀ j < (image linked).length,
      (initial.mem.perm (linkedAddress linked + BitVec.ofNat 64 j)).x = true)
    (verifierApart : ∀ j < (image linked).length,
      let a := linkedAddress linked + BitVec.ofNat 64 j
      let child := verifierEntry linked (linkedAddress linked) (Edge.verify.prepare hashed)
      ¬(Secp256k1Verify.RISCV64.stack child).Contains a ∧ ¬(destination child).Contains a)
    (initialSavedReadable : ∀ i < 13,
      (Access.read (frameSP initial + BitVec.ofNat 64 (i * 8)) .double).permitted initial.mem = true)
:
    let child := hashEntry linked (Edge.digest.prepare before)
    let argsTick := verifyArgumentsTick linked child tick
    let argsCount := (Edge.verify.arguments linked).length
    let nativeTick := verifyBodyTick linked child tick
    ∃ final returned, VerifyStage layout ordinary linked entered hashedNative final initial hashed returned
      (peerWindow env argsTick argsCount) (env (argsTick + argsCount))
      (fun i => env (nativeTick + i)) (tailPeersAt linked env nativeTick) := by
  dsimp only
  have hashBytes := wrapper_bytes_after_hash
    (fun i h => previous.destination_byte lastCopy _ (caller.observed i h) (caller.saveApart i h) (caller.payloadApart i h))
    wrapperApart hash.frame
  have callerCode := caller.retained_sites hash.state.permissions hashBytes
  obtain ⟨rawInput, destinationPtr⟩ := verifier_after_hash copies hash.returns hash.digest visible
    offSaves offPayload offHash hash.frame
  have reference := (congrArg Secp256k1Verify.reference rawInput).trans (linked_reference (inputs initial))
  have pc : hashed.pc = linkedAddress linked + BitVec.ofNat 64 Edge.verify.setupOffset := hash.pc
  let callee := verifierEntry linked (linkedAddress linked) (Edge.verify.prepare hashed)
  have args := verifier_arguments_after_hash copies.sequence hash.returns hash.pc
  have savedLink := args.returnPC
  have calleeSP := args.stackPtr
  have after := verifier_resident_from_hash previous lastCopy copies.sequence hash imageSeparation resident
  have permissions : SamePermission initial callee := by
    intro p
    rw [args.mem]
    exact hash.state.permissions p
  have eager : Discv5.Reseed.RISCV64.KeepsEager initial.mem callee.mem := by
    rw [args.mem]
    exact (previous.eager.trans lastCopy.eager).trans hash.eager
  obtain ⟨loaded, curve, executable⟩ := verifier_loader_entry args placement after permissions eager
  have savedReadable (slot : Nat) (within : slot < 13) :
      (Access.read (frameSP initial + BitVec.ofNat 64 (slot * 8)) .double).permitted hashed.mem = true := by
    apply restore_read_with_permissions (fun _ _ => hash.state.permissions _) _ (initialSavedReadable slot within)
    intro _ _ ready
    exact hash.eager _ ((previous.eager.trans lastCopy.eager) _ ready)
  have tailGrants (returned : CPU) (result : UserResult callee returned)
      (permissions : SamePermission initial returned)
      (kept : ∀ a, layout.observed a → ¬(Secp256k1Verify.RISCV64.stack callee).Contains a →
        ¬(destination callee).Contains a → returned.mem.cells a = hashed.mem.cells a) :
      FetchForBlock returned (statusSites linked (decide (returned.reg 10 = 0))) ∧
        FetchForBlock (statusExit returned) (exitSuffix linked) := by
    have code := caller.retained_sites permissions (out := returned) fun i inside => by
      obtain ⟨offStack, offOutput⟩ := verifierApart i inside
      exact (read8_of_cell _ (kept _ (caller.observed i inside) offStack offOutput)).trans (hashBytes i inside)
    have restore (slot : Nat) (within : slot < 13) :
        (Access.read (returned.reg 2 + BitVec.ofNat 64 (slot * 8)) .double).permitted returned.mem = true := by
      rw [result.result.sp, calleeSP]
      apply restore_read_from_cells (before := hashed.mem) _ (savedReadable slot within)
      intro j byte
      change j < 8 at byte
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have fit : slot * 8 + j < 104 := by omega
      apply kept _ (saved _ fit) _ (outputApart _ fit)
      have low := loadedStack.1
      have high := loadedStack.2
      have saveAddress : (frameSP initial + BitVec.ofNat 64 (slot * 8 + j)).toNat =
          (frameSP initial).toNat + (slot * 8 + j) := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : slot * 8 + j < 2^64),
          Nat.mod_eq_of_lt (by omega : (frameSP initial).toNat + (slot * 8 + j) < 2^64)]
      have stackAddress : (callee.reg 2 - 1936#64).toNat = (frameSP initial).toNat - 1936 := by
        rw [calleeSP]
        bv_omega
      change ¬((callee.reg 2 - 1936#64).toNat ≤ _ ∧
        (frameSP initial + BitVec.ofNat 64 (slot * 8 + j)).toNat < (callee.reg 2 - 1936#64).toNat + 1936)
      rw [stackAddress, saveAddress]
      omega
    exact tail_grants_of_loader (result.result.pc.trans savedLink) code
      (fun i inside => (congrArg (·.x) (permissions _)) ▸ execImage i inside) restore
  let hashChild := hashEntry linked (Edge.digest.prepare before)
  let argsTick := verifyArgumentsTick linked hashChild tick
  let argsCount := (Edge.verify.arguments linked).length
  let nativeTick := verifyBodyTick linked hashChild tick
  obtain ⟨ready, child, returned, middle, events, instructions, final, args, branch, run, branchEffects, context, middleView, bound, branchSeen, bodySeen, first, suffix,
    view, system, ram, verify, _, status, answer, frame⟩ :=
    verify_from_parent linked platform hash.state.view hash.state.system hash.state.permissions hash.state.frame pc
      (fun i h => callerCode i (edge_sites .verify linked i h)) loaded curve (by simpa only [args.scope] using observed) executable reference
      (peerWindow env argsTick argsCount) (peerWindow_length ..) (env (argsTick + argsCount))
      (fun i => env (nativeTick + i)) tailGrants (tailPeersAt linked env nativeTick)
      (tailPeersAt_length linked env nativeTick)
  have abi := abi_after_hash_and_verifier copies hash.returns hash.gp hash.tp hash.frame loadedStack saved
    returnEven verify outputApart frame
  refine ⟨final, returned, ⟨⟨ready, child, middle, events, instructions, args, branch, run, branchEffects, context, middleView, bound, branchSeen, bodySeen, first, suffix⟩,
    view, system, ram, verify, rawInput, abi, status, ?_, frame⟩⟩
  cases h : Discv5.IDVerify.reference (inputs initial) with
  | invalidKey =>
    rw [h] at answer
    exact answer
  | checked ok =>
    rw [h] at answer
    simpa only [destinationPtr] using answer

end Discv5.IDVerify.RISCV64
