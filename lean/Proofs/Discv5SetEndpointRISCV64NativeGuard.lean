import Proofs.Discv5SetEndpointRISCV64Children
import Proofs.Discv5SetEndpointRISCV64ChildBoundary

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine link)
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem entry_away {p : Discv5.Bucket.RISCV64.Placement} {initial : Machine} {base : Address}
    (entry : Entry p initial base) (i : Discv5.EntrySet.RISCV64.SiteIndex) :
    Discv5.EntrySet.RISCV64.sitePC (entrySetPC base) i ≠ link initial := by
  intro eq
  apply entry.linkOutside
  refine ⟨entryCode base, by simp [codeRegions], ?_⟩
  rw [← eq]
  apply offset_in_region (entry.textValid (entryCode base) (by simp [codeRegions]))
  change (Discv5.EntrySet.RISCV64.siteAt i).offset < 256
  have member : Discv5.EntrySet.RISCV64.siteAt i ∈ Discv5.EntrySet.RISCV64.sites := List.getElem_mem i.isLt
  generalize hs : Discv5.EntrySet.RISCV64.siteAt i = site at member ⊢
  simp only [Discv5.EntrySet.RISCV64.sites,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem copy_away {p : Discv5.Bucket.RISCV64.Placement} {initial : Machine} {base : Address}
    (entry : Entry p initial base) (site : Discv5.LoadBE.RISCV64.Site)
    (member : site ∈ Discv5.Copy.RISCV64.sites) :
    Discv5.EntrySet.RISCV64.copyPC (entrySetPC base) + BitVec.ofNat 64 site.offset ≠ link initial := by
  intro eq
  apply entry.linkOutside
  refine ⟨copyCode base, by simp [codeRegions], ?_⟩
  rw [← eq]
  apply offset_in_region (entry.textValid (copyCode base) (by simp [codeRegions]))
  change site.offset < 20
  simp only [Discv5.Copy.RISCV64.sites,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem store_away {p : Discv5.Bucket.RISCV64.Placement} {initial : Machine} {base : Address}
    (entry : Entry p initial base) (site : Discv5.LoadBE.RISCV64.Site)
    (member : site ∈ Discv5.StoreBE.RISCV64.sites) :
    storeBEPC base + BitVec.ofNat 64 site.offset ≠ link initial := by
  intro eq
  apply entry.linkOutside
  refine ⟨storeCode base, by simp [codeRegions], ?_⟩
  rw [← eq]
  apply offset_in_region (entry.textValid (storeCode base) (by simp [codeRegions]))
  change site.offset < 24
  simp only [Discv5.StoreBE.RISCV64.sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

theorem Replay.guarded {p : Discv5.Bucket.RISCV64.Placement} {base : Address}
    {initial s t : Machine} {trace : List Event} (entry : Entry p initial base)
    (run : Replay p base (link initial) s trace t) : NativeRun (link initial) s trace.length t := by
  induction run with
  | done => exact .done _
  | next i pc inside fetched decoded retired rest ih =>
    exact .next (by intro eq; exact inside (Option.some.inj (pc.symm.trans eq)))
      (.step _ _ fetched decoded retired) ih
  | entrySet offset call pc inside callerLink ready executed returned rest ih =>
    simpa only [List.length_append,List.length_map] using
      (entry_guarded (entry_away entry) (copy_away entry) executed.1).append ih
  | storeBE pc inside callerLink ready executed returned rest ih =>
    simpa only [List.length_append,List.length_map] using
      (store_guarded (store_away entry) executed.retires).append ih

end Discv5.SetEndpoint.RISCV64
