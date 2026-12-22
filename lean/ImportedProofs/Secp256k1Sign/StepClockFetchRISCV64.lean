import ImportedProofs.Secp256k1Sign.StepClockStoreRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000

open Discv5.LogDistance.RISCV64 (Site)
variable {l : LinkLayout} {base : Word} {s : CPU}

def clockOps (s : CPU) := timeOps s ++ clockStores.map ordinary

theorem clock_fragment (l : LinkLayout) (pc : s.pc = base+386) :
    Fragment l base s (clockOps s) := by
  have first := Fragment.atIndex (base := base) l 124 386 (clockTest.map ordinary)
    rfl ⟨fun _ => rfl,⟨fun _ => rfl,trivial⟩⟩ pc
  have tested : Fragment l base s (timeOps s) := by
    rw [timeOps]
    split
    · rw [List.append_nil];exact first
    next bad =>
      have ip := (sample_effect _ base pc).1
      rw [if_neg bad] at ip
      exact first.extend 127 398 _ rfl trivial ip
  exact tested.extend 128 400 _ rfl
    (by repeat' first | exact trivial | refine ⟨fun _ => rfl,?_⟩) (time_effect _ base pc).1

theorem clock_fetch (pc : s.pc = base+386) (code : Installed l base s)
    (data : Ready (clockOps s) s) (apart : ClockSpace (s.reg 9) (s.reg 20)) :
    let t := execute (clockOps s) s
    Run l base s (clockOps s) t ∧ BeforeReseed base s t (now s) ∧
      ClockWords t.mem (s.reg 9) (s.reg 20) (s.reg 21) (now s) ∧
      Installed l base t ∧ ∃ block : List Site, block.length = (clockOps s).length ∧
        LogicalLocalPath l base s block t := by
  let t := execute (clockOps s) s
  have run : Run l base s (clockOps s) t := ⟨code,clock_fragment l pc,rfl⟩
  have w : BeforeReseed base s t (now s) := clock_effect _ _ pc
  obtain ⟨path,image⟩ := run.replay data
  refine ⟨run,w,?_,image,path⟩
  rw [w.memory]
  exact clock_words _ _ _ _ _ apart

end Discv5.Step.RISCV64
