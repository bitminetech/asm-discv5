import ImportedProofs.Secp256k1Sign.StepClockStoreARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000

open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {l : LinkLayout} {base : Word} {s : State}

theorem clock_fragment (l : LinkLayout) (pc : s.pc = base+496) :
    Fragment l base s (clockTest ++ clockStores) :=
  Fragment.atIndex l 124 _ (clock_decoded l) (by decide +kernel) pc

theorem clock_fetch (pc : s.pc = base+496)
    (live : s.status = .Running) (code : (image l base).CodeLoaded s.mem)
    (tick : s.mem.canRead (s.readReg64 .x20) 8 = true)
    (state : s.mem.canRead (s.readReg64 .x19+152) 8 = true)
    (write : ClockWrites (runDecoded clockTest s))
    (apart : ClockSpace (s.readReg64 .x19) (s.readReg64 (.gpr 22))) :
    let ops := clockTest ++ clockStores
    let t := runDecoded ops s
    Run l base s (decodedEvents ops s) t ∧ BeforeReseed base s t (now s) ∧
      ClockWords t.mem (s.readReg64 .x19) (s.readReg64 (.gpr 22)) (s.readReg64 (.gpr 23)) (now s) ∧
      (image l base).CodeLoaded t.mem := by
  intro ops t
  have w : BeforeReseed base s t (now s) := clock_effect s base pc tick state write
  have run := (clock_fragment l pc).run code (w.live.trans live)
  refine ⟨run,w,?_,run.keeps_code code⟩
  rw [w.memory]
  exact clock_words _ _ _ _ _ apart

end Discv5.Step.ARM64
