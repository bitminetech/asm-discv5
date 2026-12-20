import ImportedProofs.Secp256k1Sign.RecordGuardRISCV64

namespace Discv5.RecordBuild.RISCV64
open Crypto.RISCV64
open Discv5.Reseed.RISCV64 (fetchGranules)

set_option maxRecDepth 40000
set_option maxHeartbeats 2300000

theorem payload_events (l : LinkLayout) (s : CPU) :
    wrapperObservations s (slice l 33 5) =
      fetchGranules (s.pc) 4 ++
      (fetchGranules (s.pc + 4) 4 ++
      (fetchGranules (s.pc + 4 + 4) 2 ++
      (fetchGranules (s.pc + 4 + 4 + 2) 4 ++
      (fetchGranules (s.pc + 4 + 4 + 2 + 4) 4)))) := by
  have raw : wrapperObservations s (slice l 33 5) =
      (fetchGranules (s.pc) 4 ++ []) ++
      ((fetchGranules (s.pc + 4) 4 ++ []) ++
      ((fetchGranules (s.pc + 4 + 4) 2 ++ []) ++
      ((fetchGranules (s.pc + 4 + 4 + 2) 4 ++ []) ++
      ((fetchGranules (s.pc + 4 + 4 + 2 + 4) 4 ++ []) ++
      ([]))))) := by
    cases l <;> rfl
  simpa only [List.append_nil] using raw

theorem record_events (l : LinkLayout) (s : CPU) :
    wrapperObservations s (slice l 69 5) =
      fetchGranules (s.pc) 4 ++
      (fetchGranules (s.pc + 4) 4 ++
      (fetchGranules (s.pc + 4 + 4) 2 ++
      (fetchGranules (s.pc + 4 + 4 + 2) 4 ++
      (fetchGranules (s.pc + 4 + 4 + 2 + 4) 4)))) := by
  have raw : wrapperObservations s (slice l 69 5) =
      (fetchGranules (s.pc) 4 ++ []) ++
      ((fetchGranules (s.pc + 4) 4 ++ []) ++
      ((fetchGranules (s.pc + 4 + 4) 2 ++ []) ++
      ((fetchGranules (s.pc + 4 + 4 + 2) 4 ++ []) ++
      ((fetchGranules (s.pc + 4 + 4 + 2 + 4) 4 ++ []) ++
      ([]))))) := by
    cases l <;> rfl
  simpa only [List.append_nil] using raw

end Discv5.RecordBuild.RISCV64
