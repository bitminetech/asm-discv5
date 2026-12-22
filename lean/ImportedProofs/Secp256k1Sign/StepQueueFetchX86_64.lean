import ImportedProofs.Secp256k1Sign.StepQueueX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000

open Zero.ARM64 (Within)
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : LinkLayout} {base : Word} {s : Cpu} {A : Crypto.Baseline.Authority}

theorem queue_fetch (pc : s.rip = base+586) (live : s.ms = none)
    (apart : ∀ j < 8, ¬Within (s.regs.r14+8) 16 (s.regs.r12+8+BitVec.ofNat 64 j))
    (code : Installed l A.executable base s)
    (sep : ∀ p, A.executable p → ¬A.writable p) (data : DataGrants A queueCode s) :
    let t := execute queueCode s
    Run l A.executable base s queueCode t ∧ Queued base s t ∧
      EmptyQueue (byteView t.mem) s.regs.r14 (actionSize s) ∧
      Installed l A.executable base t ∧ ∃ events, Replay A s queueCode events t := by
  have path := Fragment.atOffset (base := base) 586 queueCode
    ((queue_decoded l).slice 0 _ _ rfl) (by decide +kernel) pc
  have q := queue_effect _ _ pc live apart
  have run : Run l A.executable base s queueCode (execute queueCode s) := ⟨code,path q.live,rfl⟩
  obtain ⟨trace,image⟩ := run.replay A rfl sep data
  refine ⟨run,q,?_,image,trace⟩
  rw [q.memory,actionSize,byteView_read64]
  exact queue_words _ _

end Discv5.Step.X86_64
