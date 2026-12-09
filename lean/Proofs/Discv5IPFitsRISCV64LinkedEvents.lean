import Proofs.Discv5IPFitsRISCV64FetchGrants

namespace Discv5.IPFits.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)

def LinkedEvent (base : Address) : Event → Prop
  | .caller access => ∃ site ∈ sites, access.pc = base + BitVec.ofNat 64 site.offset
  | .lan obs => ∃ site ∈ Discv5.IPLAN.RISCV64.sites, obs.pc = lanTarget base + BitVec.ofNat 64 site.offset
  | .prefix obs => ∃ site ∈ Discv5.Model.PrefixEqual.RISCV64.sites, obs.pc = prefixTarget base + BitVec.ofNat 64 site.offset

theorem lan_replay_linked {u v : Machine} {base stop : Address} {trace : List Discv5.IPLAN.RISCV64.Observation}
    (run : Discv5.IPLAN.RISCV64.Replay (lanTarget base) stop u trace v) :
    ∀ obs ∈ trace, LinkedEvent base (.lan obs) := by
  induction run with
  | done => simp
  | next site member pc inside fetched decoded retired rest ih =>
    intro obs inTrace
    simp only [List.mem_cons] at inTrace
    rcases inTrace with rfl | inTail
    · exact ⟨site, member, rfl⟩
    · exact ih obs inTail

theorem prefix_replay_linked {u v : Machine} {base : Address} {trace : List Discv5.Model.PrefixEqual.RISCV64.Observation}
    (run : Discv5.Model.PrefixEqual.RISCV64.Replay (prefixTarget base) u trace v) :
    ∀ obs ∈ trace, LinkedEvent base (.prefix obs) := by
  induction run with
  | done => simp
  | next site member pc fetched decoded retired rest ih =>
    intro obs inTrace
    simp only [List.mem_cons] at inTrace
    rcases inTrace with rfl | inTail
    · exact ⟨site, member, rfl⟩
    · exact ih obs inTail

theorem replay_linked_events {s t : Machine} {base stop : Address} {trace : List Event}
    (run : Replay base stop s trace t) : ∀ event ∈ trace, LinkedEvent base event := by
  induction run with
  | done => simp
  | next site member pc inside fetched decoded retired rest ih =>
    intro event inTrace
    simp only [List.mem_cons] at inTrace
    rcases inTrace with rfl | inTail
    · exact ⟨site, member, rfl⟩
    · exact ih event inTail
  | @lan child middle final childTrace tail atPC inside call resume rest ih =>
    have childPC : Discv5.IPLAN.RISCV64.pc child = lanTarget base := by
      unfold Discv5.IPLAN.RISCV64.pc
      rw [atPC]
      rfl
    have childRun := call.1
    rw [childPC] at childRun
    intro event inTrace
    simp only [List.mem_append, List.mem_map] at inTrace
    rcases inTrace with ⟨obs, belongs, rfl⟩ | inTail
    · exact lan_replay_linked childRun obs belongs
    · exact ih event inTail
  | @prefixCall child middle final childTrace tail atPC inside call resume rest ih =>
    have childPC : Discv5.Model.PrefixEqual.RISCV64.pc child = prefixTarget base := by
      unfold Discv5.Model.PrefixEqual.RISCV64.pc
      rw [atPC]
      rfl
    have childRun := call.1
    rw [childPC] at childRun
    intro event inTrace
    simp only [List.mem_append, List.mem_map] at inTrace
    rcases inTrace with ⟨obs, belongs, rfl⟩ | inTail
    · exact prefix_replay_linked childRun obs belongs
    · exact ih event inTail

end Discv5.IPFits.RISCV64
