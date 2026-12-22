import ImportedProofs.Secp256k1Sign.StepQueueARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000

open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {l : LinkLayout} {base : Word} {s : State}

theorem queue_fetch (pc : s.pc = base+540) (access : QueueAccess s)
    (live : s.status = .Running) (code : (image l base).CodeLoaded s.mem) :
    let t := runDecoded queueCode s
    Run l base s (decodedEvents queueCode s) t ∧ Queued base s t ∧
      EmptyQueue t.mem (s.readReg64 (.gpr 23)) (actionSize s) ∧ (image l base).CodeLoaded t.mem := by
  have path := Fragment.atIndex (base := base) l 135 queueCode (queue_decoded l) (by decide +kernel) pc
  have q := queue_effect _ _ pc access
  have run := path.run code (q.live.trans live)
  refine ⟨run,q,?_,run.keeps_code code⟩
  rw [q.memory]
  exact queue_words _ _

end Discv5.Step.ARM64
