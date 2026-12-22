import ImportedProofs.Secp256k1Sign.StepKeyRunRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000

/-- Only the call site continues through a child replay. -/
inductive Resumed (l : LinkLayout) (base : Word) (n : Nat) (s : CPU) : CPU → Prop where
  | skip (other : s.pc ≠ base+300) : Resumed l base n s s
  | call {u p layout m out trace} (pc : s.pc = base+300)
      (child : KeyRun l base s u n p layout m out trace) : Resumed l base n s (keyResume u)

def Resolved (s t : CPU) (base : Word) (b : Stream) (p n : Nat) : Head → Prop
  | .done => t.pc = base+358 ∧ n = 0 ∧ scan b p n = some []
  | .malformed => t.pc = base+530 ∧ t.reg 10 = 3 ∧ scan b p n = none
  | .item sz tag =>
    Item s.mem.read8 (s.reg 22) (s.reg 23) b p n sz tag ∧
    t.pc = base+(if body b p sz.toNat tag.toNat then 348 else 530) ∧
    t.reg 10 = 3

theorem Resumed.local_path {l : LinkLayout} {base : Word} {n : Nat} {s t : CPU}
    (resume : Resumed l base n s t) (other : s.pc ≠ base+300) : t = s := by
  cases resume with
  | skip => rfl
  | call pc => exact (other pc).elim

theorem resolve {l : LinkLayout} {base : Word} {n p : Nat} {b : Stream} {s t u : CPU}
    (frame : Frame s t) (v : Visited s t base b p n (head b p n))
    (resume : Resumed l base n t u) :
    Retained s u n ∧ Resolved s u base b p n (head b p n) := by
  cases which : head b p n with
  | done =>
    rw [which] at v
    have same := resume.local_path (by rw [v.1]; bv_omega)
    subst u
    exact ⟨frame.retain n,v⟩
  | malformed =>
    rw [which] at v
    have same := resume.local_path (by rw [v.1]; bv_omega)
    subst u
    exact ⟨frame.retain n,v⟩
  | item size kind =>
    rw [which] at v
    obtain ⟨result,checked,out⟩ := v
    cases result with
    | localResult valid =>
      have same := resume.local_path (by rw [out.1]; split <;> bv_omega)
      subst u
      refine ⟨frame.retain n,checked.item,?_,out.2⟩
      rw [← checked.valid]
      exact out.1
    | owned q len =>
      have input : KeyInput s.mem.read8 (s.reg 22) (s.reg 23) b p q len := checked.legal
      have fits : len < 2^64 := lt_of_le_of_lt input.bound (by decide)
      cases resume with
      | skip no => exact (no out.1).elim
      | call pc child =>
        obtain ⟨pc',status,k⟩ := key_run child pc out.2.1 out.2.2 fits
        refine ⟨(frame.retain n).trans k,checked.item,?_,status⟩
        rw [frame.memory] at pc'
        rw [← checked.valid]
        exact pc'

end Discv5.Step.RISCV64
