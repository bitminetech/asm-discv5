import Proofs.Discv5CandidateInsertX86_64CloserEntry
import Proofs.Discv5CandidateInsertX86_64EqualLift

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in)
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

abbrev CloserSite := Fin 18
abbrev CloserRead := Discv5.Model.Closer.X86_64.DataRead

def closerReadAddress : CloserRead → Address × Nat
  | .inputWord p => (p, 8)
  | .returnWord p => (p, 8)

def closerAccess (base : Address) (event : Discv5.Model.Closer.X86_64.Observation) : Access :=
  let site := Discv5.Model.Closer.X86_64.siteAt (event.1 - base).toNat
  let width := site.map (fun i => (Discv5.Model.Closer.X86_64.instructionAt i).len)
  ⟨event.1, width.getD 0, event.2.map closerReadAddress, none⟩

theorem closer_site_lookup (base : Address) (i : CloserSite) :
    Discv5.Model.Closer.X86_64.siteAt
      (Discv5.Model.Closer.X86_64.sitePC base i - base).toNat = some i := by
  have checked : ∀ j : CloserSite, Discv5.Model.Closer.X86_64.siteAt
      (BitVec.ofNat 64 Discv5.Model.Closer.X86_64.offsets[j.val]!).toNat = some j := by decide +kernel
  change Discv5.Model.Closer.X86_64.siteAt (base + BitVec.ofNat 64 Discv5.Model.Closer.X86_64.offsets[i.val]! - base).toNat = _
  rw [BitVec.add_comm, BitVec.add_sub_cancel]
  exact checked i

theorem closer_outside_caller (base : Address) (i : CloserSite) :
    (Discv5.Model.Closer.X86_64.sitePC (closerPC base) i - base).toNat ∉ offsets := by
  have checked : ∀ j : CloserSite,
      (BitVec.ofNat 64 Discv5.Model.Closer.X86_64.offsets[j.val]! - 64#64).toNat ∉ offsets := by decide +kernel
  change (base - 64#64 + BitVec.ofNat 64 Discv5.Model.Closer.X86_64.offsets[i.val]! - base).toNat ∉ offsets
  rw [relative_cancel]
  exact checked i

theorem closer_find_absent (base : Address) (s : Cpu) (i : CloserSite)
    (here : s.rip = Discv5.Model.Closer.X86_64.sitePC (closerPC base) i) :
    Discv5.CandidateFind.X86_64.fetch (findPC base) s = none := by
  have first : ∀ j : CloserSite, ¬(BitVec.ofNat 64 Discv5.Model.Closer.X86_64.offsets[j.val]! + 96#64).toNat <
      Discv5.CandidateFind.Image.x86_64Bytes.length := by decide +kernel
  have second : ∀ j : CloserSite, Discv5.Model.ByteEqual.X86_64.siteAt
      (BitVec.ofNat 64 Discv5.Model.Closer.X86_64.offsets[j.val]! + 11168#64).toNat = none := by decide +kernel
  have arithmetic1 (off : Address) : base - 64#64 + off - findPC base = off + 96#64 := by
    simpa [findPC] using relative_difference base off 64#64 160#64
  have arithmetic2 (off : Address) : base - 64#64 + off - equalPC base = off + 11168#64 := by
    simpa [equalPC] using relative_difference base off 64#64 11232#64
  unfold Discv5.CandidateFind.X86_64.fetch
  rw [here]
  change (if (base - 64#64 + BitVec.ofNat 64 Discv5.Model.Closer.X86_64.offsets[i.val]! - findPC base).toNat < _ then _ else _) = _
  rw [arithmetic1, if_neg (first i), find_target]
  unfold Discv5.Model.ByteEqual.X86_64.fetch
  rw [here]
  change (do let site ← Discv5.Model.ByteEqual.X86_64.siteAt (base - 64#64 + BitVec.ofNat 64 Discv5.Model.Closer.X86_64.offsets[i.val]! - equalPC base).toNat; _) = _
  rw [arithmetic2, second i]
  rfl

private theorem closer_shape (s : Cpu) (i : CloserSite) :
    observe s (Discv5.Model.Closer.X86_64.instructionAt i) =
      ⟨s.rip, (Discv5.Model.Closer.X86_64.instructionAt i).len,
       (Discv5.Model.Closer.X86_64.observe (Discv5.Model.Closer.X86_64.instructionAt i) s).2.map closerReadAddress, none⟩ := by
  have finite : ∀ i : CloserSite, i.val < 18 := fun i => i.isLt
  have variants : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 ∨ i.val = 11 ∨ i.val = 12 ∨ i.val = 13 ∨ i.val = 14 ∨ i.val = 15 ∨ i.val = 16 ∨ i.val = 17 := by have := finite i; omega
  rcases variants with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals
    have same (n : Nat) (h : i.val = n) : i = ⟨n, h ▸ i.isLt⟩ := Fin.ext h
    rw [same _ h]
    rfl

theorem inlineCloser {a : Authority} {initial s t : Cpu} {events : List Discv5.Model.Closer.X86_64.Observation}
    (entry : Entry a initial) (run : Discv5.Model.Closer.X86_64.Replay (closerPC initial.rip) s events t) :
    NativeTrace initial.rip (continuation initial) s (events.map (closerAccess (closerPC initial.rip))) t := by
  induction run with
  | done => exact .done _
  | @next current final tail i here live fetched rest ih =>
    have region : (⟨closerPC initial.rip, Discv5.Model.Closer.Image.x86_64Bytes.length⟩ : Region) ∈ code initial.rip := by simp [code]
    have valid := entry.codeValid _ region
    have bounds : ∀ j : CloserSite, Discv5.Model.Closer.X86_64.offsets[j.val]! < Discv5.Model.Closer.Image.x86_64Bytes.length := by decide +kernel
    have within : (⟨closerPC initial.rip, Discv5.Model.Closer.Image.x86_64Bytes.length⟩ : Region).Contains current.rip := by
      rw [here]
      exact offset_in valid (bounds i)
    have running : current.rip ≠ continuation initial := fun hit => entry.returnOutside _ (List.mem_append_left _ region) (hit ▸ within)
    have fetchedNative : nativeFetch initial.rip current = some (Discv5.Model.Closer.X86_64.instructionAt i) := by
      unfold nativeFetch fetch
      rw [here, if_neg (closer_outside_caller _ i)]
      rw [closer_find_absent _ _ i here, fetched]
      rfl
    have stepTrace := NativeTrace.next running live fetchedNative ih
    rw [closer_shape current i, here] at stepTrace
    have first : (Discv5.Model.Closer.X86_64.observe (Discv5.Model.Closer.X86_64.instructionAt i) current).1 = current.rip := rfl
    simpa only [List.map_cons, closerAccess, first, here, closer_site_lookup, Option.map_some, Option.getD_some] using stepTrace

end Discv5.CandidateInsert.X86_64
