import ImportedProofs.Discv5ChallengeNew.RISCV64.RandomCalls
import ImportedProofs.Discv5ChallengeNew.RISCV64.RandomPrepare

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Reseed.RISCV64 (VirtualState TranslatedMemory)
open Discv5.Random.RISCV64
  (entered wholeFrame stateRegion outputRegion wrapperRegion shaAddress remaining copyEntered CopyRegionGrant)
open Discv5.MessageDecrypt.RISCV64 (childView)

def RandomChildLayout (layout : TranslatedMemory) (linked : LinkedImage) (child : CPU) : TranslatedMemory :=
  restrictOwnership layout (Discv5.Random.RISCV64.callerBacking layout linked child)

theorem random_wrapper_code_loan {linked : LinkedImage} {initial : CPU} {a : Addr}
    (inside : (wrapperRegion linked).Contains a) : InLoans (readLoans linked initial) a := by
  refine ⟨⟨randomBase (wrappedAddress linked), 156⟩, by simp [readLoans, codeLoans], ?_⟩
  rw [random_address]
  exact inside

theorem random_deployment_from_layout {layout ordinary p linked initial machine current native}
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
    (copy :
      let child := childView (randomScope linked initial current) current
      let opened := entered linked child
      let placement := RandomChildLayout layout linked child
      ∀ digest q, digest.reg 2 = opened.reg 2 → 0 < remaining digest →
        (outputRegion digest).Valid →
        (∀ a, (outputRegion digest).Contains a → (outputRegion opened).Contains a) →
        VirtualState placement q (copyEntered linked digest) → SystemRegistersAgree native q →
        RAMFrame ordinary native q → CopyRegionGrant placement callee linked (copyEntered linked digest) q) :
    let child := childView (randomScope linked initial current) current
    Discv5.Random.RISCV64.DeploymentGrant (RandomChildLayout layout linked child)
      ordinary callee linked (entered linked child) native := by
  dsimp only
  let child := childView (randomScope linked initial current) current
  have ⟨_, state⟩ := random_state_loan (current := child) entry root
  have scope := random_chunk_is_slot (current := child) (linked := linked) entry.slotFits fit pointer count
  have unrelated (a : Addr) (held : InLoans (readLoans linked initial) a) :
      ¬(counter initial).Contains a := fun used =>
    entry.separated a ⟨counter initial, by simp [writeLoans], used⟩ held
  refine ⟨random_sha_granted entry resources sp code, random_prepare_granted entry resources sp root alignedRoot,
    ?_, ?_, ?_, ?_, ?_, ordinaryMap, copy⟩
  · intro a overlap
    have storage := random_stack_loan (current := child) entry.stackDepth sp a overlap.2
    exact entry.separated a ⟨wholeStack initial, by simp [writeLoans], storage⟩ (random_wrapper_code_loan overlap.1)
  · intro a overlap
    rcases state a overlap.2 with key | counter
    · exact wrapperKey a overlap.1 key
    · exact unrelated a (random_wrapper_code_loan overlap.1) counter
  · intro a overlap
    exact entry.separated a ⟨slot initial, by simp [writeLoans], scope a overlap.2⟩ (random_wrapper_code_loan overlap.1)
  · intro a overlap
    rcases state a overlap.2 with key | counter
    · exact shaKey a overlap.1 key
    · exact unrelated a (random_sha_code_loan overlap.1) counter
  · intro a overlap
    exact entry.separated a ⟨slot initial, by simp [writeLoans], scope a overlap.2⟩ (random_sha_code_loan overlap.1)

end Discv5.ChallengeNew.RISCV64
