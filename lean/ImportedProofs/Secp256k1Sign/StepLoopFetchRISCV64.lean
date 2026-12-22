import ImportedProofs.Secp256k1Sign.StepDispatchRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000

open Discv5.LogDistance.RISCV64 (Site)

variable {s : CPU} {b : Stream} {p n : Nat} {es : List Event}
  {base : Word} {l : LinkLayout}

theorem loop_fetch (pc : s.pc = base+444) (cur : Cursor s.mem.read8 (s.reg 22) (s.reg 23) b p n es)
    (code : Installed l base s) (data : Ready (loopCode.map ordinary) s) :
    let t := execute (loopCode.map ordinary) s
    Run l base s (loopCode.map ordinary) t ∧ Installed l base t ∧
      (∃ block : List Site, block.length = loopCode.length ∧ LogicalLocalPath l base s block t) ∧ Kept s t ∧
      Cursor t.mem.read8 (t.reg 22) (t.reg 23) b p n es ∧
      t.pc = base + (if es = [] then 516 else 448) := by
  intro t
  obtain ⟨ip,k⟩ := loop_effect s base pc
  have r : Run l base s (loopCode.map ordinary) t := ⟨code,loop_fragment l pc,rfl⟩
  obtain ⟨⟨block,len,path⟩,loaded⟩ := r.replay data
  refine ⟨r,loaded,⟨block,by simpa using len,path⟩,k,?_,?_⟩
  · rw [k.memory,k.args 22 (by decide),k.args 23 (by decide)]
    exact cur
  · simp only [cur.done] at ip
    exact ip

end Discv5.Step.RISCV64
