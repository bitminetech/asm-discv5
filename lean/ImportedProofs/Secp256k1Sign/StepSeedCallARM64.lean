import ImportedProofs.Secp256k1Sign.StepSeedARM64
import ImportedProofs.Secp256k1Sign.StepClockFetchARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000

open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Discv5.Reseed.ARM64 (keyAddress)

variable {l : LinkLayout} {base : Word} {s t : State} {i : Input}

def seedEntry (l : LinkLayout) (base : Word) (t : State) :=
  (t.writeReg64 .lr (t.pc + 4)).setPC (base + BitVec.ofInt 64 (targetOffset l .reseed))

theorem BeforeReseed.launch (h : BeforeReseed base s t (now s))
    (code : (image l base).CodeLoaded t.mem) (live : s.status = .Running) :
    Run l base t (decodedEvents [branch l .reseed] t) (seedEntry l base t) := by
  have ran := branch_run l .reseed base t h.pc code (h.live.trans live)
  rw [call_effect l .reseed base t h.pc] at ran
  exact ran

theorem BeforeReseed.payload (h : BeforeReseed base s t (now s))
    (src : ClockInput s.mem (s.readReg64 .x19) (s.readReg64 .x20) i)
    (apart : SeedSpace (s.readReg64 .x19) (s.readReg64 .x20) (s.readReg64 (.gpr 22)))
    (es : List Event) :
    let u := seedEntry l base t
    SeedInput u.mem (keyAddress u) (u.readReg64 .x1) i ∧ now s = (Discv5.Step.start i es).now := by
  change SeedInput t.mem (t.readReg64 .x0 + 112) (t.readReg64 .x1) i ∧ _
  rw [h.memory,h.state,h.entropy]
  refine ⟨src.after apart,?_⟩
  rw [now,prior,sample,src.prior,src.sample]
  rfl

end Discv5.Step.ARM64
