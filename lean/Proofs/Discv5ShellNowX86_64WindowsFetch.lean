import Proofs.Discv5ShellNowX86_64WindowsReplay
import Proofs.Discv5ENREndpointX86_64Memory

namespace Discv5.ShellNow.X86_64.Windows
open X86 Discv5.Baseline
open Discv5.ENREndpoint.X86_64 (region_offset)

def CodeStable (initial s : Cpu) : Prop :=
  ∀ a, (text initial.rip).Contains a → s.mem.read a = initial.mem.read a

theorem fetch_main {g : Grants} {api : Val} {initial s : Cpu} (e : Entry g api initial)
    (stable : CodeStable initial s) (off n : Nat) (fits : off + n ≤ image.length)
    (pc : s.rip = initial.rip + BitVec.ofNat 64 off) :
    fetch s n = (image.drop off).take n := by
  apply List.ext_getElem
  · simp [fetch, List.length_take, List.length_drop]
    omega
  · intro j inFetch _
    have jn : j < n := by simpa [fetch] using inFetch
    have inside : off + j < image.length := by omega
    simp only [fetch, List.getElem_map, List.getElem_range, pc,
      List.getElem_take, List.getElem_drop]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have member : (text initial.rip).Contains (initial.rip + BitVec.ofNat 64 (off+j)) :=
      region_offset _ e.codeValid _ inside
    rw [stable _ member, e.main _ inside, getElem!_pos image _ inside]
    exact UInt8.ofNat_toNat ..


def ImportStable (initial s : Cpu) : Prop :=
  ∀ a, (importCode initial.rip).Contains a → s.mem.read a = initial.mem.read a

theorem fetch_import {g : Grants} {api : Val} {initial s : Cpu} (e : Entry g api initial)
    (stable : ImportStable initial s) (pc : s.rip = (importCode initial.rip).base) :
    fetch s importImage.length = importImage := by
  apply List.ext_getElem
  · simp [fetch]
  · intro j inFetch _
    have inside : j < importImage.length := by simpa [fetch] using inFetch
    simp only [fetch, List.getElem_map, List.getElem_range, pc]
    rw [stable _ (region_offset _ e.importValid j inside), e.imported _ inside,
      getElem!_pos importImage _ inside]
    exact UInt8.ofNat_toNat ..

end Discv5.ShellNow.X86_64.Windows
