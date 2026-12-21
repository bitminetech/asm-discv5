import ImportedProofs.Secp256k1Sign.InitCapPathRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LogDistance.RISCV64 (Site)
open Discv5.RecordBuild.RISCV64 (ordinary StepOp Follows AccessReady projectAt expectedAt execute)
open Discv5.Reseed.RISCV64 (step_preserves_permission)

set_option maxRecDepth 54000
set_option maxHeartbeats 6000000

variable {l : LinkLayout} {base : Addr} {s : CPU}

theorem cap_member (l : LinkLayout) (a : Bool) (n : Nat) :
    ∀ site ∈ capCode l a n, site ∈ sites l := by
  intro site h
  cases a <;> simp only [capCode,if_true,Bool.false_eq_true,if_false,List.mem_append,List.not_mem_nil,or_false] at h
  · rcases h with h | h <;> exact List.mem_of_mem_drop (List.mem_of_mem_take h)
  · rcases h with (h | h) | h <;> exact List.mem_of_mem_drop (List.mem_of_mem_take h)

theorem cap_path (k n : Nat) (src bound dst v : Addr)
    (layout : ∀ m, (capCode l m n).map projectAt = (capSteps k src bound dst m).map expectedAt)
    (installed : Installed l base s)
    (start : s.pc = base + BitVec.ofNat 64 k)
    (read : s.mem.read64 (s.reg 9 + src) = v)
    (load : (Access.read (s.reg 9 + src) .double).permitted s.mem = true)
    (store : (Access.write (s.reg 7 + dst) .double).permitted s.mem = true) :
    LogicalLocalPath l base s (capCode l (decide (bound < v)) n)
      (evalOps s (capOps src bound dst (decide (bound < v)))) := by
  have same (m : Bool) : execute (capSteps k src bound dst m) s =
      evalOps s (capOps src bound dst m) := by cases m <;> rfl
  rw [← same]
  exact follow_path installed (cap_member _ _ _) (layout _) (cap_follows _ _ _ _ _ start read load store)

theorem layout4 (l : LinkLayout) (m : Bool) :
    (capCode l m 49).map projectAt = (capSteps 140 128 32 16 m).map expectedAt := by
  cases l <;> cases m <;> rfl

theorem layout6 (l : LinkLayout) (m : Bool) :
    (capCode l m 54).map projectAt = (capSteps 158 136 128 24 m).map expectedAt := by
  cases l <;> cases m <;> rfl

end Discv5.Init.RISCV64
