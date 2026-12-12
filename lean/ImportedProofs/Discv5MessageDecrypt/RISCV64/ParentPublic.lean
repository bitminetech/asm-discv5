import ImportedProofs.Discv5MessageDecrypt.RISCV64.ParentPublicTail

namespace Discv5.MessageDecrypt.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Reference (AES128Key ByteList)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (TranslatedMemory)

set_option maxRecDepth 24000
set_option maxHeartbeats 8000000

theorem whole_observations_public {layoutA layoutB : TranslatedMemory} {ordinaryA ordinaryB : Addr → Prop}
    {linked : LinkedImage} {s t : CPU} {scheduleA : PeerPlan layoutA ordinaryA} {scheduleB : PeerPlan layoutB ordinaryB}
    {tickA tickB : Nat} {x y retA retB : RegisterMachine} {a b : ByteList} {h j : Header} {k l : AES128Key}
    {capacity : Nat} {eventsA eventsB : List Access} (same : PublicInput s t a b h j k l capacity)
    (left : ParentEntry linked s a h k capacity) (right : ParentEntry linked t b j l capacity)
    (la : WholeRun layoutA ordinaryA linked s a h k capacity x scheduleA tickA eventsA retA)
    (rb : WholeRun layoutB ordinaryB linked t b j l capacity y scheduleB tickB eventsB retB) :
    eventsA = eventsB := by
  obtain ⟨g₁, suffix₁, ⟨_, setup₁, _⟩, trace₁, tail₁⟩ := la
  obtain ⟨g₂, suffix₂, ⟨_, setup₂, _⟩, trace₂, tail₂⟩ := rb
  have data := setup_data_public same
  have setupEvents := joined_access_public setup₁ setup₂ (by
    rw [data_of_observations _ _ (prologue_scalar linked), data_of_observations _ _ (prologue_scalar linked),
      setup_observations, setup_observations, data])
  have guard := guard_paths_public same left right
  have tails : suffix₁ = suffix₂ := by
    by_cases short : (sealed a.bytes h).size < 17
    · have short₂ : (sealed b.bytes j).size < 17 := same.input ▸ short
      rw [if_pos short] at tail₁
      rw [if_pos short₂] at tail₂
      exact short_observations_public same (parent_gate left) (parent_gate right) tail₁ tail₂
    · have short₂ : ¬(sealed b.bytes j).size < 17 := same.input ▸ short
      rw [if_neg short] at tail₁
      rw [if_neg short₂] at tail₂
      exact long_observations_public same left right (Nat.le_of_not_lt short) tail₁ tail₂
  rw [trace₁,trace₂,prefixEvents,prefixEvents,setupEvents,guard,tails]

#print axioms whole_observations_public
end Discv5.MessageDecrypt.RISCV64
