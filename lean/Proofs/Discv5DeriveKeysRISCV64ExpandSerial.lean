import Proofs.Discv5DeriveKeysRISCV64ExpandLoop

namespace Discv5.DeriveKeys.RISCV64

open Crypto.RISCV64 Crypto.Reference Crypto.HKDFSHA256
open Crypto.HMACSHA256.RISCV64 (ProgramExecution routineAddress)
open Crypto.HKDFSHA256.RISCV64
open HashTrace

set_option maxHeartbeats 3800000
set_option maxRecDepth 16000

theorem expansion_success (u : CPU) (i : Input) (secret : ByteArray) :
    expandStatus (expansion u) (keyList i secret) (context i) 32 = 0 := by
  have space : ¬ (224 < hkdfExpandScratchRequired (context i) ∨ 56 < hkdfExpandOutputRequired 32) := by
    simp only [hkdfExpandScratchRequired, context, info_size]; decide +kernel
  change (hkdfExpand (keyList i secret) (context i) 32 224 56).status = 0
  rw [hkdfExpand, if_neg (by decide), if_neg space]
  rfl

/-- The requested output is exactly one SHA-256 digest. Retain the public
    event decompositions for that block to check the reserved registers. -/
theorem expand_execution {base : Addr} {u : CPU} {i : Input} {secret : ByteArray}
    (c : ExpandCall base u (expansion u) (keyList i secret) (context i) 32) :
    ∃ v events, Expansion (base := base)
      ⟨u, expansion u, keyList i secret, context i, 32, c⟩ v events := by
  have success := expansion_success u i secret
  have room := expand_room_of_status success
  obtain ⟨checked, first, checkRun, checkCount, preflight, front⟩ := c.preflight_with_events
  obtain ⟨keyed, keyObs, sub, keyRun, keyCount, keyShape, keyTrace, keyResult⟩ :=
    c.normalize_key checkRun preflight success
  have throughKey := checkRun.append keyRun
  obtain ⟨copied, infoObs, infoRun, infoShape, infoCount, infoResult⟩ :=
    c.copy_info room.scratch throughKey keyResult
  have throughInfo := throughKey.append infoRun
  obtain ⟨start, seedObs, seedRun, seedCount, inv, seedShape⟩ :=
    c.seed_loop room throughInfo infoResult
  have throughSeed := throughInfo.append seedRun
  obtain ⟨head, blockObs, blockRun, blockCount, finished, ⟨trace⟩⟩ :=
    c.expand_block room throughSeed inv (by decide)
  have throughBlock := throughSeed.append blockRun
  obtain ⟨out, endObs, back, endCount, result, endShape⟩ :=
    c.leave_loop room throughBlock finished success
  refine ⟨out, _, throughBlock.append back, ?_, result, ?_⟩
  · change (((first ++ keyObs) ++ infoObs ++ seedObs) ++ blockObs ++ endObs).length ≤
      expandStepBound (keyList i secret).bytes.size (context i).bytes.size
    simp only [List.length_append, expandStepBound]
    omega
  · change Good base (((first ++ keyObs) ++ infoObs ++ seedObs) ++ blockObs ++ endObs)
    rw [front, keyShape, infoShape, seedShape, endShape]
    have next := preflight.next
    rw [success] at next
    have pc : checked.pc = routineAddress base expand + 94#64 := next.1
    refine good_append.mpr ⟨good_append.mpr ⟨good_append.mpr ⟨good_append.mpr
      ⟨good_append.mpr ⟨initial _ _ _, good_append.mpr ⟨key_setup pc, key_good rfl keyTrace⟩⟩,
       good_append.mpr ⟨context_setup keyResult.pc, copy_info_good _ _ _ _⟩⟩,
      seed_setup infoResult.pc⟩, block_sites inv trace⟩, last_sites finished⟩

end Discv5.DeriveKeys.RISCV64
