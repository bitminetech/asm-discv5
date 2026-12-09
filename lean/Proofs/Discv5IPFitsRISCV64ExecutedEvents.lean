import Models.Discv5IPFitsRISCV64Claims
import Proofs.Discv5IPFitsRISCV64Native

namespace Discv5.IPFits.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)

theorem lan_executed_events {base stop : Address} {s t : Machine} {trace : List Discv5.IPLAN.RISCV64.Observation}
    (run : Discv5.IPLAN.RISCV64.Replay (lanTarget base) stop s trace t) :
    ∀ event ∈ trace, ExecutedEvent base (.lan event) := by
  induction run with
  | done => simp
  | @next before after final tail site member pc inside fetched decoded retired rest ih =>
    intro event belongs
    simp only [List.mem_cons] at belongs
    rcases belongs with rfl | belongs
    · exact ⟨site, before, after, member, rfl, pc, fetched, decoded, retired⟩
    · exact ih event belongs

theorem prefix_executed_events {base : Address} {s t : Machine} {trace : List Discv5.Model.PrefixEqual.RISCV64.Observation}
    (run : Discv5.Model.PrefixEqual.RISCV64.Replay (prefixTarget base) s trace t) :
    ∀ event ∈ trace, ExecutedEvent base (.prefix event) := by
  induction run with
  | done => simp
  | @next before after final tail site member pc fetched decoded retired rest ih =>
    intro event belongs
    simp only [List.mem_cons] at belongs
    rcases belongs with rfl | belongs
    · exact ⟨site, before, after, member, rfl, pc, fetched, decoded, retired⟩
    · exact ih event belongs

theorem replay_executed_events {base stop : Address} {s t : Machine} {trace : List Event}
    (run : Replay base stop s trace t) : ∀ event ∈ trace, ExecutedEvent base event := by
  induction run with
  | done => simp
  | @next before after final tail site member pc inside fetched decoded retired rest ih =>
    intro event belongs
    simp only [List.mem_cons] at belongs
    rcases belongs with rfl | belongs
    · exact ⟨site, before, after, member, rfl, pc, fetched, decoded, retired⟩
    · exact ih event belongs
  | @lan child middle final childTrace tail atPC inside call resume rest ih =>
    have childPC : Discv5.IPLAN.RISCV64.pc child = lanTarget base := by
      unfold Discv5.IPLAN.RISCV64.pc
      rw [atPC]
      rfl
    have childRun := call.1
    rw [childPC] at childRun
    intro event belongs
    simp only [List.mem_append, List.mem_map] at belongs
    rcases belongs with ⟨obs, present, rfl⟩ | belongs
    · exact lan_executed_events childRun obs present
    · exact ih event belongs
  | @prefixCall child middle final childTrace tail atPC inside call resume rest ih =>
    have childPC : Discv5.Model.PrefixEqual.RISCV64.pc child = prefixTarget base := by
      unfold Discv5.Model.PrefixEqual.RISCV64.pc
      rw [atPC]
      rfl
    have childRun := call.1
    rw [childPC] at childRun
    intro event belongs
    simp only [List.mem_append, List.mem_map] at belongs
    rcases belongs with ⟨obs, present, rfl⟩ | belongs
    · exact prefix_executed_events childRun obs present
    · exact ih event belongs

end Discv5.IPFits.RISCV64
