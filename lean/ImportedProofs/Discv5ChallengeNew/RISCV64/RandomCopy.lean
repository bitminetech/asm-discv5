import ImportedProofs.Discv5ChallengeNew.RISCV64.RandomDeployment

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)
open Discv5.Random.RISCV64
  (entered outputRegion wholeFrame copyEntered copyAddress CopyRegionGrant
    native_copy_registers copy_geometry portion remaining)
open Discv5.Model.ByteEqual.RISCV64 (region_contains_offset)

theorem random_copy_address (linked : LinkedImage) :
    copyAddress linked = copyBase (wrappedAddress linked) := by cases linked <;> rfl

theorem random_copy_region {layout ordinary p linked initial machine child digest q}
    {callee : Discv5.Copy.RISCV64.Placement}
    (entry : Entry layout ordinary p linked initial machine)
    (map : ∀ a, callee.physical a = layout.backing a)
    (native : Discv5.Copy.RISCV64.Entry callee (copyAddress linked) q)
    (view : VirtualState (RandomChildLayout layout linked child) q (copyEntered linked digest))
    (sp : digest.reg 2 = (entered linked child).reg 2)
    (room : 480 ≤ ((entered linked child).reg 2).toNat)
    (top : ((entered linked child).reg 2).toNat + 208 ≤ 2^64)
    (stack : ∀ a, (wholeFrame (entered linked child)).Contains a → (wholeStack initial).Contains a)
    (output : ∀ a, (outputRegion digest).Contains a → (outputRegion (entered linked child)).Contains a)
    (slotLoan : ∀ a, (outputRegion (entered linked child)).Contains a → (slot initial).Contains a) :
    CopyRegionGrant (RandomChildLayout layout linked child) callee linked (copyEntered linked digest) q := by
  obtain ⟨dst, src, size, _⟩ := native_copy_registers view
  obtain ⟨vdst, vsrc, vsize, _, _⟩ := copy_geometry linked digest
  have sizeBound : portion digest ≤ 32 := Nat.min_le_right _ _
  have extent : (Discv5.Copy.RISCV64.output q).size = portion digest := by
    rw [size, vsize, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have destination (i : Nat) (inside : i < (Discv5.Copy.RISCV64.output q).size) :
      (outputRegion (entered linked child)).Contains
        (Discv5.Copy.RISCV64.pointer q + BitVec.ofNat 64 i) := by
    apply output
    have cell := region_contains_offset _ native.outputFit i inside
    change (Discv5.Copy.RISCV64.pointer q).toNat ≤ _ ∧
      _ < (Discv5.Copy.RISCV64.pointer q).toNat + (Discv5.Copy.RISCV64.output q).size at cell
    change (digest.reg 18).toNat ≤ _ ∧ _ < (digest.reg 18).toNat + remaining digest
    rw [dst, vdst, extent] at cell
    exact ⟨cell.1, lt_of_lt_of_le cell.2 (Nat.add_le_add_left (Nat.min_le_left _ _) _)⟩
  have source (i : Nat) (inside : i < (Discv5.Copy.RISCV64.output q).size) :
      (wholeFrame (entered linked child)).Contains
        (Discv5.Copy.RISCV64.sourcePointer q + BitVec.ofNat 64 i) := by
    let bottom := (entered linked child).reg 2
    change 480 ≤ bottom.toNat at room
    change bottom.toNat + 208 ≤ 2^64 at top
    rw [src, vsrc, sp]
    have shifted : (bottom + 176#64 + BitVec.ofNat 64 i).toNat = bottom.toNat + 176 + i := by
      have iBound : i < 32 := by omega
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]
      change ((bottom.toNat + 176) % 2^64 + i % 2^64) % 2^64 = _
      rw [Nat.mod_eq_of_lt (show bottom.toNat + 176 < 2^64 by omega),
        Nat.mod_eq_of_lt (show i < 2^64 by omega), Nat.mod_eq_of_lt (by omega)]
    change (bottom - 480#64).toNat ≤ _ ∧ _ < (bottom - 480#64).toNat + 688
    rw [shifted, BitVec.toNat_sub_of_le room]
    change bottom.toNat - 480 ≤ bottom.toNat + 176 + i ∧
      bottom.toNat + 176 + i < bottom.toNat - 480 + 688
    omega
  have stackRead (a : Addr) (held : (wholeStack initial).Contains a) :
      protectedAddress linked initial a :=
    ⟨wholeStack initial, List.mem_append_right _ (by simp [writeLoans]), held⟩
  have slotWrite (a : Addr) (held : (slot initial).Contains a) :
      InLoans (writeLoans initial) a := ⟨slot initial, by simp [writeLoans], held⟩
  refine ⟨native, map, ?_, ?_, ?_, ?_, ?_⟩
  · intro a within
    apply entry.observes
    refine ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_)), within⟩
    rw [random_copy_address]
    simp [codeLoans]
  · intro i within
    exact entry.observes _ (stackRead _ (stack _ (source i within)))
  · intro i within
    exact entry.observes _ ⟨slot initial, List.mem_append_right _ (by simp [writeLoans]),
      slotLoan _ (destination i within)⟩
  · intro i within
    exact ⟨entry.owned _ (slotWrite _ (slotLoan _ (destination i within))),
      _, Or.inr (Or.inr (destination i within)), rfl⟩
  · intro i within a observed same
    exact entry.unique _ (slotWrite _ (slotLoan _ (destination i within))) a observed same

open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.MessageDecrypt.RISCV64 (childView)
open Discv5.Random.RISCV64 (DeploymentGrant wrapperRegion shaAddress)

theorem random_deployment_from_native_copy {layout ordinary p linked initial machine current native}
    {callee : Discv5.Copy.RISCV64.Placement}
    (entry : Entry layout ordinary p linked initial machine)
    (resources : StageResources linked initial current)
    (sp : current.reg 2 = frame initial)
    (root : current.reg 10 = cpuRoot initial) (alignedRoot : (cpuRoot initial).toNat % 8 = 0)
    {offset : Nat} (fit : offset + 16 ≤ 136)
    (pointer : current.reg 11 = initial.reg 11 + BitVec.ofNat 64 offset)
    (count : current.reg 12 = 16#64) (code : RandomSHAImage linked initial)
    (wrapperKey : ∀ a, (wrapperRegion linked).Contains a → ¬(randomKey initial).Contains a)
    (shaKey : ∀ a, (callerImage (shaAddress linked)).Contains a → ¬(randomKey initial).Contains a)
    (ordinaryMap : ∀ a, ordinary a → callee.ordinary a)
    (map : ∀ a, callee.physical a = layout.backing a)
    (copy :
      let child := childView (randomScope linked initial current) current
      let opened := entered linked child
      ∀ digest q, digest.reg 2 = opened.reg 2 → 0 < remaining digest →
        (outputRegion digest).Valid →
        (∀ a, (outputRegion digest).Contains a → (outputRegion opened).Contains a) →
        VirtualState (RandomChildLayout layout linked child) q (copyEntered linked digest) →
        SystemRegistersAgree native q → RAMFrame ordinary native q →
        Discv5.Copy.RISCV64.Entry callee (copyAddress linked) q) :
    let child := childView (randomScope linked initial current) current
    DeploymentGrant (RandomChildLayout layout linked child) ordinary callee linked (entered linked child) native := by
  apply random_deployment_from_layout entry resources sp root alignedRoot fit pointer count code
    wrapperKey shaKey ordinaryMap
  dsimp only
  intro digest q stable positive valid subset view system ram
  let child := childView (randomScope linked initial current) current
  have childSP : child.reg 2 = frame initial := sp
  have savedSP : (entered linked child).reg 2 = Discv5.Reseed.RISCV64.frame child :=
    (Discv5.Random.RISCV64.entry_registers linked child).1
  have ⟨_, room, top, _⟩ := random_stack_positions entry.stackDepth entry.stackAligned childSP
  rw [← savedSP] at room top
  exact random_copy_region entry map (copy digest q stable positive valid subset view system ram)
    view stable room top (random_stack_loan entry.stackDepth childSP)
    subset (random_chunk_is_slot entry.slotFits fit pointer count)

end Discv5.ChallengeNew.RISCV64
