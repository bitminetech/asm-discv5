import ImportedProofs.Secp256k1Sign.StepKeyRunARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000

/-- Only the call site continues through a child replay. -/
inductive Resumed (l : LinkLayout) (base : Word) (n : Nat) (s : State) : State → Prop where
  | skip (other : s.pc ≠ base+380) : Resumed l base n s s
  | call {u trace} (pc : s.pc = base+380)
      (child : KeyRun l base s u n trace) : Resumed l base n s (keyResume u)

def Resolved (s t : State) (base : Word) (b : Stream) (p n : Nat) : Head → Prop
  | .done => t.pc = base+460 ∧ n = 0 ∧ scan b p n = some []
  | .malformed => t.pc = base+680 ∧ t.readReg64 .x0 = 3 ∧ scan b p n = none
  | .item sz tag =>
    Item s.mem.read8 (position s) (limit s) b p n sz tag ∧
    t.pc = base+(if body b p sz.toNat tag.toNat then 444 else 680) ∧
    t.readReg64 .x0 = 3

theorem Resumed.local_path {l : LinkLayout} {base : Word} {n : Nat} {s t : State}
    (resume : Resumed l base n s t) (other : s.pc ≠ base+380) : t = s := by
  cases resume with
  | skip => rfl
  | call pc => exact (other pc).elim

theorem resolve {l : LinkLayout} {base : Word} {n p : Nat} {b : Stream} {s t u : State}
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
      have input : KeyInput s.mem.read8 (position s) (limit s) b p q len := checked.legal
      have fits : len < 2^64 := lt_of_le_of_lt input.bound (by decide)
      cases resume with
      | skip no => exact (no out.1).elim
      | call pc child =>
        obtain ⟨pc',status,k⟩ := key_run child out.2.1 out.2.2 fits
        refine ⟨(frame.retain n).trans k,checked.item,?_,status⟩
        rw [frame.memory] at pc'
        rw [← checked.valid]
        exact pc'

end Discv5.Step.ARM64
