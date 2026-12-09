import Proofs.Discv5IPFitsRISCV64InputSafety

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
namespace Discv5.IPFits.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Placement Access observe)

def callerStores (i : Index) : Bool :=
  match (siteAt i).scalar with
  | .STORE _ => true
  | _ => false

def callerLoads (i : Index) : Bool :=
  match (siteAt i).scalar with
  | .LOAD _ => true
  | _ => false

theorem caller_store_sites (i : Index) : callerStores i = true ↔ 1 ≤ i.val ∧ i.val ≤ 13 := by
  revert i
  decide

theorem caller_load_sites (i : Index) : callerLoads i = true ↔
    i.val = 18 ∨ i.val = 22 ∨ i.val = 26 ∨ i.val = 32 ∨ i.val = 37 ∨
    i.val = 41 ∨ i.val = 47 ∨ i.val = 54 ∨ i.val = 57 ∨ i.val = 58 ∨
    i.val = 68 ∨ i.val = 74 ∨ i.val = 84 ∨ i.val = 90 ∨
    (94 ≤ i.val ∧ i.val ≤ 106) := by
  revert i
  decide

def CallerWriteSite (base : Address) : Event → Prop
  | .caller access => access.write ≠ none → ∃ i : Index, 1 ≤ i.val ∧ i.val ≤ 13 ∧ access.pc = sitePC base i
  | .lan _ | .prefix _ => True

theorem caller_observation_store_site (base : Address) (s : Machine) (i : Index)
    (writes : (observed s (sitePC base i) (siteAt i)).write ≠ none) :
    1 ≤ i.val ∧ i.val ≤ 13 := by
  apply (caller_store_sites i).mp
  cases form : (siteAt i).scalar <;> simp_all [callerStores, observed, observe]

theorem replay_caller_write_sites {s t : Machine} {base stop : Address} {trace : List Event}
    (run : Replay base stop s trace t) : ∀ event ∈ trace, CallerWriteSite base event := by
  induction run with
  | done => simp
  | next site member pc inside fetched decoded retired rest ih =>
    intro event belongs
    simp only [List.mem_cons] at belongs
    rcases belongs with rfl | tail
    · obtain ⟨i, rfl⟩ := site_for member
      intro writes
      have bounds := caller_observation_store_site base _ i writes
      exact ⟨i, bounds.1, bounds.2, rfl⟩
    · exact ih event tail
  | lan pc inside call resume rest ih =>
    intro event belongs
    simp only [List.mem_append, List.mem_map] at belongs
    rcases belongs with ⟨obs, _, rfl⟩ | tail
    · trivial
    · exact ih event tail
  | prefixCall pc inside call resume rest ih =>
    intro event belongs
    simp only [List.mem_append, List.mem_map] at belongs
    rcases belongs with ⟨obs, _, rfl⟩ | tail
    · trivial
    · exact ih event tail

def childNoStore (site : Discv5.LoadBE.RISCV64.Site) : Bool :=
  match site.scalar with
  | .STORE _ => false
  | _ => true

theorem lan_sites_no_store : ∀ site ∈ Discv5.IPLAN.RISCV64.sites, childNoStore site = true := by
  decide

theorem prefix_sites_no_store : ∀ site ∈ Discv5.Model.PrefixEqual.RISCV64.sites, childNoStore site = true := by
  decide

def LinkedWriteSite (base : Address) : Event → Prop
  | .caller access => access.write ≠ none → ∃ i : Index, 1 ≤ i.val ∧ i.val ≤ 13 ∧ access.pc = sitePC base i
  | .lan obs => ∃ site ∈ Discv5.IPLAN.RISCV64.sites,
      childNoStore site = true ∧ obs.pc = lanTarget base + BitVec.ofNat 64 site.offset
  | .prefix obs => ∃ site ∈ Discv5.Model.PrefixEqual.RISCV64.sites,
      childNoStore site = true ∧ obs.pc = prefixTarget base + BitVec.ofNat 64 site.offset

theorem replay_linked_write_sites {s t : Machine} {base stop : Address} {trace : List Event}
    (run : Replay base stop s trace t) : ∀ event ∈ trace, LinkedWriteSite base event := by
  intro event belongs
  have linked := replay_linked_events run event belongs
  have caller := replay_caller_write_sites run event belongs
  cases event with
  | caller access => exact caller
  | lan obs =>
    obtain ⟨site, member, pc⟩ := linked
    exact ⟨site, member, lan_sites_no_store site member, pc⟩
  | «prefix» obs =>
    obtain ⟨site, member, pc⟩ := linked
    exact ⟨site, member, prefix_sites_no_store site member, pc⟩

end Discv5.IPFits.RISCV64
