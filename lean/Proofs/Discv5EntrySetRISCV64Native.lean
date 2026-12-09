import Proofs.Discv5EntrySetRISCV64Copy
import Models.Discv5EntrySetRISCV64Native

namespace Discv5.EntrySet.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Encoding link)

private def convert : Discv5.LoadBE.RISCV64.Encoding → Encoding
  | .compressed w => .compressed w
  | .base w => .base w

private theorem converted_fetch (e : Discv5.LoadBE.RISCV64.Encoding) :
    (convert e).fetchResult = e.fetchResult := by cases e <;> rfl
private theorem converted_decode (e : Discv5.LoadBE.RISCV64.Encoding) :
    (convert e).decode = e.decode := by cases e <;> rfl
private theorem converted_width (e : Discv5.LoadBE.RISCV64.Encoding) :
    (convert e).width = e.width := by cases e <;> rfl

private theorem copy_retire {site : Discv5.LoadBE.RISCV64.Site}
    (member : site ∈ Discv5.Copy.RISCV64.sites) :
    Discv5.Copy.RISCV64.retireDecoded site.encoding.width site.instr =
      retireDecoded site.encoding.width site.instr := by
  simp only [Discv5.Copy.RISCV64.sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem NativeRun.append {stop : Address} {s t u : Machine} {n m : Nat}
    (a : NativeRun stop s n t) (b : NativeRun stop t m u) : NativeRun stop s (n+m) u := by
  induction a with
  | done => simpa using b
  | next away step tail ih => simpa [Nat.succ_add] using NativeRun.next away step (ih b)

private theorem copy_native {base stop : Address} {s t : Machine}
    {trace : List Discv5.Copy.RISCV64.Access}
    (away : ∀ site ∈ Discv5.Copy.RISCV64.sites, base + BitVec.ofNat 64 site.offset ≠ stop)
    (body : Discv5.Copy.RISCV64.Retires base s trace t) : NativeRun stop s trace.length t := by
  induction body with
  | done => exact .done _
  | next site member pc fetched decoded retired kept tail ih =>
    apply NativeRun.next ?_ (.step (convert site.encoding) site.instr ?_ ?_ ?_) ih
    · intro same
      exact away site member (Option.some.inj (pc.symm.trans same))
    · rw [converted_fetch]; exact fetched
    · rw [converted_decode]; exact decoded
    · rw [converted_width, ← copy_retire member]; exact retired

private theorem in_region {base : Address} {size off : Nat}
    (valid : (Region.mk base size).Valid) (bound : off < size) :
    (Region.mk base size).Contains (base + BitVec.ofNat 64 off) := by
  change base.toNat + size ≤ 2^64 at valid
  simp only [Region.Contains, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show off < 2^64 by omega),
    Nat.mod_eq_of_lt (show base.toNat + off < 2^64 by omega)]
  omega

private theorem copy_away {p : Discv5.Bucket.RISCV64.Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) : ∀ site ∈ Discv5.Copy.RISCV64.sites,
      copyPC base + BitVec.ofNat 64 site.offset ≠ link s := by
  intro site member equal
  apply entry.linkOutside
  refine ⟨copyCode base, by exact List.mem_cons_of_mem _ (List.mem_singleton_self _), ?_⟩
  rw [← equal]
  apply in_region (entry.textValid _ (by exact List.mem_cons_of_mem _ (List.mem_singleton_self _)))
  exact Discv5.Copy.RISCV64.siteBound member

theorem replay_native {p : Discv5.Bucket.RISCV64.Placement} {initial s t : Machine}
    {base : Address} {trace : List Access} (entry : Entry p initial base)
    (run : Replay base (link initial) s trace t) : NativeRun (link initial) s trace.length t := by
  induction run with
  | done => exact .done _
  | next i pc away fetched decoded retired tail ih =>
    apply NativeRun.next ?_ (.step (siteAt i).encoding (siteAt i).instr fetched decoded retired) ih
    intro same
    exact away (Option.some.inj (pc.symm.trans same))
  | copy offset linked pc away callLink executed returned tail ih =>
    have one := copy_native (copy_away entry) executed.retires
    have both := one.append ih
    simpa [List.length_append, List.length_map] using both

theorem completed_native {p : Discv5.Bucket.RISCV64.Placement} {s t : Machine}
    {base : Address} {trace : List Access} (entry : Entry p s base)
    (done : Completed base s t trace) : NativeRun (link s) s trace.length t :=
  replay_native entry done.1

end Discv5.EntrySet.RISCV64
