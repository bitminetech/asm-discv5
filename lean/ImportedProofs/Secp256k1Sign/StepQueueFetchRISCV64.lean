import ImportedProofs.Secp256k1Sign.StepQueueRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000

open Zero.ARM64 (Within)
open Discv5.LogDistance.RISCV64 (Site)

variable {l : LinkLayout} {base : Word} {s : CPU}

theorem queue_fetch (pc : s.pc = base+426)
    (apart : ∀ j < 8, ¬Within (s.reg 21+8) 16 (s.reg 19+8+BitVec.ofNat 64 j))
    (code : Installed l base s) (data : Ready (queueCode.map ordinary) s) :
    let ops := queueCode.map ordinary
    let t := execute ops s
    Run l base s ops t ∧ Queued base s t ∧ EmptyQueue t.mem (s.reg 21) (actionSize s) ∧
      Installed l base t ∧ ∃ block : List Site, block.length = ops.length ∧
        LogicalLocalPath l base s block t := by
  intro ops t
  have f := Fragment.atIndex (base := base) l 135 426 ops rfl
    (by repeat' first | exact trivial | refine ⟨fun _ => rfl,?_⟩) pc
  have q : Queued base s t := queue_effect _ _ pc apart
  have run : Run l base s ops t := ⟨code,f,rfl⟩
  obtain ⟨path,image⟩ := run.replay data
  refine ⟨run,q,?_,image,path⟩
  rw [q.memory]
  exact queue_words _ _

end Discv5.Step.RISCV64
