import ImportedProofs.Secp256k1Sign.StepKeyRunX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000

/-- Only the call site continues through a child replay. -/
inductive Resumed (l : LinkLayout) (base : Word) (n : Nat) (s : Cpu) : Cpu → Prop where
  | skip (other : s.rip ≠ base+406) : Resumed l base n s s
  | call {u auth trace} (pc : s.rip = base+406)
      (bad : canonical (base+710) = true) (ok : canonical (base+478) = true)
      (child : KeyRun l base s u n auth trace) : Resumed l base n s (keyResume u)

def Resolved (s t : Cpu) (base : Word) (b : Stream) (p n : Nat) : Head → Prop
  | .done => t.rip = base+491 ∧ n = 0 ∧ scan b p n = some []
  | .malformed => t.rip = base+710 ∧ t.regs.rax = 3 ∧ scan b p n = none
  | .item sz tag =>
    Item s.mem.read (position s) (limit s) b p n sz tag ∧
    t.rip = base+(if body b p sz.toNat tag.toNat then 478 else 710) ∧
    t.regs.rax = 3

theorem Resumed.local_path {l : LinkLayout} {base : Word} {n : Nat} {s t : Cpu}
    (resume : Resumed l base n s t) (other : s.rip ≠ base+406) : t = s := by
  cases resume with
  | skip => rfl
  | call pc => exact (other pc).elim

theorem resolve {l : LinkLayout} {base : Word} {n p : Nat} {b : Stream} {s t u : Cpu}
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
      have input : KeyInput s.mem.read (position s) (limit s) b p q len := checked.legal
      have fits : len < 2^64 := lt_of_le_of_lt input.bound (by decide)
      cases resume with
      | skip no => exact (no out.1).elim
      | call pc bad ok child =>
        obtain ⟨pc',status,k⟩ := key_run child out.2.1 out.2.2 fits bad ok
        refine ⟨(frame.retain n).trans k,checked.item,?_,status⟩
        rw [frame.memory] at pc'
        rw [← checked.valid]
        exact pc'

end Discv5.Step.X86_64
