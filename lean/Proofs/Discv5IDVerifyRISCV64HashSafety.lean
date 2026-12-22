import Proofs.Discv5IDVerifyRISCV64HashPermissions
import Proofs.Discv5IDVerifyRISCV64HashReturn

namespace Discv5.IDVerify.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
  (TranslatedMemory grantFetches grantData nativeCopyObservation ObservedPeerSHAPath)
open Discv5.Hash.RISCV64
  (LinkedImage HashSchedule HashNativeRun hashObservations wrappedAddress destination
    linkObservation digestKind wrapperFrame Target)

theorem hash_local_within {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {linked : LinkedImage} {base : Addr} {start final : RegisterMachine} {peers code events}
    (ran : Discv5.Hash.RISCV64.ScheduledLocal layout ordinary linked base start peers code events final) :
    ∀ a ∈ events, a.Within layout.observed := by
  induction ran with
  | nil => simp
  | @cons before next final peer peers site tail remaining s op _ atSite fetch data _ _ _ _ ih =>
    intro a member
    rcases List.mem_append.mp member with head | suffix
    · rcases List.mem_append.mp head with instruction | memory
      · exact observation_within (grantFetches fetch atSite.executable atSite.even (long_instruction_scalar atSite.bits)
          a instruction)
      · exact observation_within (grantData atSite.valid data atSite.data a memory)
    · exact ih a suffix

private theorem sha_within {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {base : Addr} {m final : RegisterMachine} {peers instructions events}
    (ran : ObservedPeerSHAPath layout ordinary base m peers instructions events final) :
    ∀ a ∈ events, a.Within layout.observed := by
  induction ran with
  | nil => simp
  | cons _ _ _ _ _ _ grant _ _ _ _ ih =>
    intro a member
    exact (List.mem_append.mp member).elim (fun h => observation_within (grant a h)) (ih a)

theorem fixed_hash_link (linked : LinkedImage) (kind : Target) {a : Access}
    (member : a ∈ linkObservation linked kind) :
    ∃ offset width, a = .fetch (wrappedAddress linked + BitVec.ofNat 64 offset) width ∧ offset + width ≤ 102 := by
  cases kind with
  | copy =>
    have sites : linkObservation linked .copy = [Access.fetch (wrappedAddress linked + 50#64) 2,
        Access.fetch (wrappedAddress linked + 52#64) 2] := by cases linked <;> decide +kernel
    rw [sites] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact ⟨50, 2, rfl, by decide⟩
    · exact ⟨52, 2, rfl, by decide⟩
  | sha =>
    have sites : linkObservation linked .sha = [Access.fetch (wrappedAddress linked + 62#64) 2,
        Access.fetch (wrappedAddress linked + 64#64) 2] := by cases linked <;> decide +kernel
    rw [sites] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact ⟨62, 2, rfl, by decide⟩
    · exact ⟨64, 2, rfl, by decide⟩
  | keccak =>
    have sites : linkObservation linked .keccak = [Access.fetch (wrappedAddress linked + 68#64) 4] := by
      cases linked <;> decide +kernel
    rw [sites] at member
    obtain rfl := List.mem_singleton.mp member
    exact ⟨68, 4, rfl, by decide⟩

theorem canonical_copy_within {layout : TranslatedMemory} {base source dest : Addr} {n : Nat}
    (fit : base.toNat + 20 ≤ 2^64) (aligned : base.toNat % 4 = 0)
    (code : ∀ p, (Discv5.Copy.RISCV64.codeRegion base).Contains p → layout.observed p)
    (input : ∀ i < n, layout.observed (source + BitVec.ofNat 64 i))
    (output : ∀ i < n, layout.observed (dest + BitVec.ofNat 64 i)) :
    ∀ a ∈ (Discv5.Copy.RISCV64.publicTrace base n dest source).flatMap nativeCopyObservation,
      a.Within layout.observed := by
  intro a member
  obtain ⟨e, ran, occurs⟩ := List.mem_flatMap.mp member
  simp only [nativeCopyObservation, List.mem_append] at occurs
  rcases occurs with (fetched | read) | written
  · obtain ⟨⟨pc, width⟩, granule, rfl⟩ := List.mem_map.mp fetched
    exact fun i h => code _ (Discv5.Copy.RISCV64.trace_fetchSpans ran aligned fit granule i h)
  · cases atRead : e.read with
    | none => simp [atRead] at read
    | some p =>
      simp [atRead] at read
      subst a
      have point := List.mem_filterMap.mpr ⟨e, ran, atRead⟩
      rw [Discv5.Copy.RISCV64.trace_reads] at point
      obtain ⟨i, inRange, rfl⟩ := List.mem_map.mp point
      intro j width
      have zero : j = 0 := by change j < 1 at width; omega
      simpa [zero] using input i (List.mem_range.mp inRange)
  · cases atWrite : e.write with
    | none => simp [atWrite] at written
    | some p =>
      simp [atWrite] at written
      subst a
      have point := List.mem_filterMap.mpr ⟨e, ran, atWrite⟩
      rw [Discv5.Copy.RISCV64.trace_writes] at point
      obtain ⟨i, inRange, rfl⟩ := List.mem_map.mp point
      intro j width
      have zero : j = 0 := by change j < 1 at width; omega
      simpa [zero] using output i (List.mem_range.mp inRange)

theorem hash_sha_within {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {linked : LinkedImage} {s : CPU} {schedule : HashSchedule layout ordinary linked s}
    {m final : RegisterMachine} {events : List Access} (run : HashNativeRun layout ordinary linked s schedule m events final)
    (selector : s.reg 13 = 0)
    (code : ∀ i < 102, layout.observed (wrappedAddress linked + BitVec.ofNat 64 i))
    (copyCode : ∀ p, (Discv5.Copy.RISCV64.codeRegion (destination linked .copy)).Contains p → layout.observed p)
    (src : ∀ i < (s.reg 11).toNat, layout.observed (s.reg 10 + BitVec.ofNat 64 i))
    (dst : ∀ i < (s.reg 11).toNat, layout.observed (wrapperFrame s + 136#64 + BitVec.ofNat 64 i)) :
    ∀ a ∈ events, a.Within layout.observed := by
  have link (target : Target) (a : Access) (seen : a ∈ linkObservation linked target) :
      a.Within layout.observed := by
    obtain ⟨off, width, rfl, fits⟩ := fixed_hash_link linked target seen
    intro i inside
    change i < width at inside
    change layout.observed (wrappedAddress linked + BitVec.ofNat 64 off + BitVec.ofNat 64 i)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact code (off + i) (by omega)
  have fit : (destination linked .copy).toNat + 20 ≤ 2^64 := by cases linked <;> decide +kernel
  have align : (destination linked .copy).toNat % 4 = 0 := by cases linked <;> decide +kernel
  have selected : digestKind (s.reg 13) = .sha := by rw [selector]; rfl
  cases run with
  | performed setup digest _ tail =>
    cases setup with
    | complete prefixRun _ _ _ _ args select _ _ =>
      cases digest with
      | keccak _ rejected => exact (rejected selector).elim
      | sha _ _ child _ =>
        rw [selected] at tail
        cases tail with
        | complete resume restore ret =>
          intro a member
          simp only [hashObservations, selected, List.mem_append] at member
          rcases member with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h
          · exact hash_local_within prefixRun a h
          · exact link .copy a h
          · exact canonical_copy_within fit align copyCode src dst a h
          · exact hash_local_within args a h
          · exact hash_local_within select a h
          · exact link .sha a h
          · exact sha_within child a h
          · exact hash_local_within (if_pos rfl ▸ resume) a h
          · exact hash_local_within restore a h
          · exact hash_local_within ret a h

end Discv5.IDVerify.RISCV64
