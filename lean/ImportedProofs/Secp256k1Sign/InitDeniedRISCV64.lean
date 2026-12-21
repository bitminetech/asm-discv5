import ImportedProofs.Secp256k1Sign.InitKeyKeepRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64

set_option maxRecDepth 46000
set_option maxHeartbeats 3800000
attribute [local irreducible] reference

variable {s u v : CPU} {f : Frame} {p : LeafPlan f} {a : Config} {tr : StartTrace}

def rejectState (v : CPU) := evalArgs keyTest v
def returned (v : CPU) := exitState v

structure Isolation (p : LeafPlan f) (s : CPU) : Prop where
  config : OutsideKey p f.config 152
  output : OutsideKey p f.output stateSize
  apart : ∀ i < stateSize, Outside s (f.output + BitVec.ofNat 64 i)
  stack : OutsideKey p (frameSP s) 104

theorem Started.globals (h : Started p s u v a tr) (j : Reg) (which : j = 3 ∨ j = 4) :
    v.reg j = s.reg j := by
  obtain ⟨r,m,run⟩ := h.key
  have kept := run.post.globals j which
  rw [r.entered] at kept
  obtain ⟨g,n,last,proj,eq⟩ := h.stage
  have prev : u.reg j = (invoke p.link f .stage (startCPU s)).reg j := by
    rw [eq]
    rcases which with rfl | rfl
    · exact proj.gp
    · exact proj.tp
  change v.reg j = _ at kept
  rcases which with rfl | rfl <;>
    simp (config := {decide := true}) [invoke,entryState,atKey,evalArgs,keyArgs,startCPU,
      openedState,prepare,saves,savedRegs,arguments,Instruction.step,CPU.advance,CPU.write,
      CPU.reg,CPU.put] at kept prev ⊢ <;> exact kept.trans prev

theorem Started.rejected (h : Started p s u v a tr) (isolation : Isolation p s)
    (bad : a.scalar = none) :
    Settled (frame s) (rejectState v) a (resultBytes s s) 2 ∧
    StackSaved s (rejectState v) := by
  have unchanged := h.untouched isolation.output isolation.apart
  have closed := Discv5.Init.RISCV64.rejected h.result.pos h.result.result bad unchanged
  have mem : (rejectState v).mem = v.mem :=
    (key_invalid h.result.pos h.result.result bad).2
  refine ⟨by rw [h.launch.matchFrame]; exact closed,?_⟩
  have globals (j : Reg) (which : j = 3 ∨ j = 4) : (rejectState v).reg j = s.reg j := by
    rw [← h.globals j which,rejectState,evalArgs,key_check v f.base h.result.pos.pc]
    rcases which with rfl | rfl <;> simp (config := {decide := true}) [CPU.put,CPU.reg]
  refine ⟨?_,globals 3 (.inl rfl),globals 4 (.inr rfl)⟩
  intro i hi
  rw [mem]
  exact h.kept isolation.stack i hi

theorem Started.invalid (h : Started p s u v a tr) (isolation : Isolation p s)
    (bad : a.scalar = none) (even : s.reg 1 &&& ~~~(1#64) = s.reg 1) :
    Result s (rejectState v) (returned (rejectState v)) a := by
  obtain ⟨closed,stack⟩ := h.rejected isolation bad
  exact closed.finish stack even

end Discv5.Init.RISCV64
