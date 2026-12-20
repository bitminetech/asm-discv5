import ImportedProofs.Secp256k1Sign.CopyLoaderRISCV64
import ImportedProofs.Secp256k1Sign.StackTraceRISCV64
import ImportedProofs.Discv5ReseedRISCV64.LocalSafety

namespace Discv5.IDSign.RISCV64

open LeanRV64D
open Discv5.Copy.RISCV64 (Placement)
open Discv5.Reseed.RISCV64 (VirtualState PeerWrite PeerPlatform)
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (SamePermission TranslatedMemory WrapperFetchPermission store_preserves_executable
  step_keeps_permissions step_preserves_permission)
open Discv5.LogDistance.RISCV64 (Site)

private theorem executable_byte_after_instruction (i : Instruction) (s : CPU) (a : Addr)
    (exec : (s.mem.perm a).x = true)
    (allowed : ∀ access ∈ i.op.accesses s, access.permitted s.mem = true) :
    (i.step s).mem.read8 a = s.mem.read8 a := by
  rcases i with ⟨op, width⟩
  cases op
  case store w src reg offset =>
    have grant := allowed (.write (s.reg reg + offset) w) (by simp [Op.accesses])
    simp only [Access.permitted, Bool.and_eq_true] at grant
    exact store_preserves_executable exec grant.2 (s.reg src)
  case branch => simp only [Instruction.step]; split <;> rfl
  all_goals rfl

private theorem before_instruction (ops : List Instruction) (s : CPU)
    (allowed : ∀ access ∈ Reseed.RISCV64.dataTrace ops s, access.permitted s.mem = true) (n : Nat) :
    let atStep := (ops.take n).foldl (fun st op => op.step st) s
    SamePermission s atStep ∧
      (∀ a, (s.mem.perm a).x = true → atStep.mem.read8 a = s.mem.read8 a) ∧
      (∀ i : Fin ops.length, i.val = n →
        ∀ access ∈ ops[i.val].op.accesses atStep, access.permitted atStep.mem = true) := by
  induction n generalizing ops s with
  | zero =>
    obtain _ | ⟨op, rest⟩ := ops
    · exact ⟨fun _ => rfl, fun _ _ => rfl, fun i => Fin.elim0 i⟩
    · refine ⟨fun _ => rfl, fun _ _ => rfl, ?_⟩
      intro i index access member
      have own : access ∈ op.op.accesses s := by simpa [index] using member
      exact allowed access (List.mem_append_left _ own)
  | succ n ih =>
    obtain _ | ⟨op, rest⟩ := ops
    · exact ⟨fun _ => rfl, fun _ _ => rfl, fun i => Fin.elim0 i⟩
    · have own : ∀ a ∈ op.op.accesses s, a.permitted s.mem = true :=
        fun a h => allowed a (List.mem_append_left _ h)
      have next : ∀ a ∈ Reseed.RISCV64.dataTrace rest (op.step s), a.permitted (op.step s).mem = true :=
        fun a h => step_preserves_permission op s a (allowed a (List.mem_append_right _ h))
      obtain ⟨rights, bytes, accesses⟩ := ih rest (op.step s) next
      have keep := step_keeps_permissions op s
      refine ⟨fun a => (keep a).trans (rights a), ?_, ?_⟩
      · intro a x
        exact (bytes a (by rwa [← keep])).trans (executable_byte_after_instruction op s a x own)
      · intro i index
        have fit : n < rest.length := by
          have inside := i.isLt
          simp only [List.length_cons, index] at inside
          omega
        have instruction : (op :: rest)[i.val] = rest[n] := by
          cases i with
          | mk val inside =>
            change val = n + 1 at index
            subst val
            rfl
        rw [instruction]
        exact accesses ⟨n, fit⟩ rfl

theorem block_grants_of_loader {linked : LinkLayout} {s : CPU} {block : List Site} {ops : List Instruction}
    (projected : block.map project = ops.map some)
    (included : ∀ site ∈ block, site ∈ sites linked)
    (atPC : ∀ i : Fin block.length, ((block.take i.val).foldl advanceSite s).pc =
      linkedAddress linked + BitVec.ofNat 64 block[i.val].offset)
    (siteLoaded : ∀ site ∈ sites linked,
      let a := linkedAddress linked + BitVec.ofNat 64 site.offset
      a.toNat % 2 = 0 ∧ WrapperFetchPermission {s with pc := a} ∧
        instructionBits s.mem a = site.encoding.fetchResult)
    (execImage : ∀ j < (image linked).length, (s.mem.perm (linkedAddress linked + BitVec.ofNat 64 j)).x = true)
    (allowed : ∀ a ∈ Reseed.RISCV64.dataTrace ops s, a.permitted s.mem = true) :
    FetchForBlock s block := by
  have mapped (i : Nat) : (block.take i).map project = (ops.take i).map some := by
    rw [List.map_take, List.map_take, projected]
  have facts (i : Fin block.length) :
      let atStep := (block.take i.val).foldl advanceSite s
      atStep.pc.toNat % 2 = 0 ∧ WrapperFetchPermission atStep ∧
        instructionBits atStep.mem atStep.pc = block[i.val].encoding.fetchResult ∧
        ∀ op, scalarOp block[i.val].instr = some op →
          ∀ a ∈ op.accesses atStep, a.permitted atStep.mem = true := by
    let site := block[i.val]
    let atStep := (block.take i.val).foldl advanceSite s
    have inImage : site ∈ sites linked := included site (List.getElem_mem _)
    have pc : atStep.pc = linkedAddress linked + BitVec.ofNat 64 site.offset := atPC i
    have eq : atStep = (ops.take i.val).foldl (fun state op => op.step state) s :=
      fold_projected_ops (s := s) (mapped i.val)
    obtain ⟨rights, bytes, access⟩ := before_instruction ops s allowed i.val
    obtain ⟨aligned, fetch, encoding⟩ := siteLoaded site inImage
    have same (j : Nat) (within : j < 4) :
        atStep.mem.read8 (linkedAddress linked + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 j) =
          s.mem.read8 (linkedAddress linked + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 j) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have fit := site_fetch_bytes linked site inImage
      exact eq.symm ▸ bytes _ (execImage (site.offset + j) (by omega))
    obtain ⟨stays, bits⟩ := retained_fetch (current := atStep) (eq.symm ▸ rights) same fetch
    change atStep.pc.toNat % 2 = 0 ∧ WrapperFetchPermission atStep ∧ _
    refine ⟨pc ▸ aligned, ?_, ?_, ?_⟩
    · have current : ({atStep with pc := linkedAddress linked + BitVec.ofNat 64 site.offset} : CPU) = atStep := by
        rw [← pc]
      exact (show WrapperFetchPermission atStep from current ▸ stays)
    · change instructionBits atStep.mem atStep.pc = _
      rw [pc]
      exact bits.trans encoding
    · intro op decoded a member
      have projection := congrArg (fun l : List (Option Instruction) => l[i.val]?) projected
      have bounds : i.val < ops.length := by
        have lengths := congrArg List.length projected
        simp only [List.length_map] at lengths
        exact lengths ▸ i.isLt
      simp only [List.getElem?_map, List.getElem?_eq_getElem i.isLt, List.getElem?_eq_getElem bounds,
        Option.map_some, Option.some.injEq, project, decoded] at projection
      have opEq := congrArg Instruction.op projection
      change a ∈ op.accesses atStep at member
      change a.permitted atStep.mem = true
      rw [eq] at member ⊢
      exact access ⟨i.val, bounds⟩ rfl a (opEq ▸ member)
  exact ⟨fun i => (facts i).1, fun i => (facts i).2.1, fun i => (facts i).2.2.1,
    fun i => (facts i).2.2.2⟩

theorem entry_grants_of_loader {layout : TranslatedMemory} {linked : LinkLayout} {s : CPU}
    (basePC : s.pc = linkedAddress linked) (caller : CallerCode layout linked s)
    (execImage : ∀ j < (image linked).length, (s.mem.perm (linkedAddress linked + BitVec.ofNat 64 j)).x = true)
    (stack : ∀ j < 13, (Access.write (frameSP s + BitVec.ofNat 64 (j * 8)) .double).permitted s.mem = true) :
    FetchForBlock s (entryPrefix linked) := by
  apply block_grants_of_loader (entry_ops linked) (fun _ h => List.mem_of_mem_take h)
    (entry_pc_before linked (linkedAddress linked) s basePC) caller.site execImage
  intro a member
  rw [entry_data] at member
  simp only [List.mem_map] at member
  obtain ⟨p, ⟨j, within, rfl⟩, rfl⟩ := member
  have bound : ∀ k ∈ [0,1,2,3,4,5,6,7,8,11,12], k < 13 := by decide +kernel
  exact stack j (bound j within)

theorem copies_from_loader {layout : TranslatedMemory} {ordinary : Addr → Prop} {p : Placement}
    {entered : RegisterMachine} {initial : CPU} {linked : LinkLayout}
    (platform : PeerPlatform layout ordinary entered initial)
    (entry : VirtualState layout entered initial) (basePC : initial.pc = linkedAddress linked)
    (mapping : ∀ a, p.physical a = layout.backing a) (ordinaryRAM : ∀ a, ordinary a → p.ordinary a)
    (caller : CallerCode layout linked initial)
    (execImage : ∀ j < (image linked).length,
      (initial.mem.perm (linkedAddress linked + BitVec.ofNat 64 j)).x = true)
    (stack : ∀ j < 13, (Access.write (frameSP initial + BitVec.ofNat 64 (j * 8)) .double).permitted initial.mem = true)
    (prefixPeers : List (Option (PeerWrite layout ordinary)))
    (prefixTicks : prefixPeers.length = (entryPrefix linked).length)
    (peers : ∀ copy, CopyPeers layout ordinary linked copy)
    (loaders : ∀ copy, ∃ backing, CopyLoader layout ordinary p entered linked initial copy backing) :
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
  apply copies_from_entry platform entry basePC mapping ordinaryRAM
    (entry_grants_of_loader basePC caller execImage stack) prefixPeers prefixTicks peers
  intro copy _ _ earlier state pc
  obtain ⟨backing, loader⟩ := loaders copy
  exact ⟨backing, earlier.open_copy state pc caller mapping entry loader⟩

end Discv5.IDSign.RISCV64
