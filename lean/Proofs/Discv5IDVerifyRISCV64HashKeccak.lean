import Proofs.Discv5IDVerifyRISCV64HashSafety

namespace Discv5.Hash.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerWrite nativeObservation)
open Discv5.IDVerify.RISCV64 (observation_within hash_local_within fixed_hash_link canonical_copy_within)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
variable {s t u : CPU} {layout : TranslatedMemory} {ram : Addr → Prop}
    {m out : RegisterMachine} {env : Nat → Option (PeerWrite layout ram)} {tick n : Nat}

private theorem keccak_within {P : Addr → Prop} {schedule : MemorySchedule P}
    {es : List Access}
    (path : VirtualKeccakTrace layout schedule env tick n m s es out t) :
    ∀ a ∈ es.flatMap nativeObservation, a.Within layout.observed := by
  induction path with
  | nil => simp
  | cons _ _ _ _ _ _ _ _ _ _ _ _ grant _ ih =>
    rw [List.flatMap_append]
    intro a member
    exact (List.mem_append.mp member).elim (fun h => observation_within (grant a h)) (ih a)

theorem keccak_hash_within {kind : Discv5.Hash.RISCV64.LinkedImage}
    {schedule : HashSchedule layout ram kind u} {es : List Access}
    (run : HashNativeRun layout ram kind u schedule m es out)
    (selector : u.reg 13 ≠ 0)
    (code : ∀ i < 102, layout.observed (wrappedAddress kind + BitVec.ofNat 64 i))
    (copyCode : ∀ p, (Discv5.Copy.RISCV64.codeRegion (Discv5.Hash.RISCV64.destination kind .copy)).Contains p → layout.observed p)
    (src : ∀ i < (u.reg 11).toNat, layout.observed (u.reg 10 + BitVec.ofNat 64 i))
    (dst : ∀ i < (u.reg 11).toNat, layout.observed (wrapperFrame u + 136#64 + BitVec.ofNat 64 i)) :
    ∀ a ∈ es, a.Within layout.observed := by
  have link (target : Target) (a : Access) (seen : a ∈ linkObservation kind target) :
      a.Within layout.observed := by
    obtain ⟨off, width, rfl, fits⟩ := fixed_hash_link kind target seen
    intro i inside
    change i < width at inside
    change layout.observed (wrappedAddress kind + BitVec.ofNat 64 off + BitVec.ofNat 64 i)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact code (off + i) (by omega)
  have fit : (Discv5.Hash.RISCV64.destination kind .copy).toNat + 20 ≤ 2^64 := by cases kind <;> decide +kernel
  have align : (Discv5.Hash.RISCV64.destination kind .copy).toNat % 4 = 0 := by cases kind <;> decide +kernel
  have selected : digestKind (u.reg 13) = .keccak := if_neg selector
  cases run with
  | performed setup digest _ tail =>
    cases setup with
    | complete prefixRun _ _ _ _ args select _ _ =>
      cases digest with
      | sha eq => exact False.elim (selector eq)
      | keccak _ _ _ child _ _ _ =>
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
          · exact link .keccak a h
          · exact keccak_within child a h
          · exact (List.not_mem_nil h).elim
          · exact hash_local_within restore a h
          · exact hash_local_within ret a h

end Discv5.Hash.RISCV64
