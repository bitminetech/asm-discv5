import Proofs.Discv5DeriveKeysX86_64Calls

namespace Discv5.DeriveKeys.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.Poly1305.X86_64 (move_effect localAccesses DataGrants DataPermitted execute_live_before)
open Crypto.P256.PointLoad.X86_64 (parentTrace local_observations scalar_access)
open Crypto.Kzg.FrFromBytes.X86_64 (wrapper_form)

set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

variable {s t u v : Cpu} {layout : LinkLayout} {a : Authority}

def accesses : List Instr → Cpu → List (Option (List DataAccess))
  | [], _ => []
  | i :: rest, s => localAccesses s i :: accesses rest (step i s)

def Allowed (a : Authority) (e : Option (List DataAccess)) : Prop :=
  ∃ xs, e = some xs ∧ ∀ x ∈ xs, DataPermitted a x

theorem access_grant (ops : List Instr) (s : Cpu)
    (valid : ∀ e ∈ accesses ops s, Allowed a e) : DataGrants a ops s := by
  induction ops generalizing s with
  | nil => trivial
  | cons i ops ih =>
    rw [accesses] at valid
    exact ⟨valid _ List.mem_cons_self, ih _ fun e h => valid e (List.mem_cons_of_mem _ h)⟩

theorem accesses_public {ops : List Instr} {off : Nat}
    (check : checkPath layout off ops = true) (pc : s.rip = t.rip)
    (left : (execute ops s).ms = none) (right : (execute ops t).ms = none)
    (eq : accesses ops s = accesses ops t) : parentTrace ops s = parentTrace ops t := by
  induction ops generalizing s t off with
  | nil => rfl
  | cons i ops ih =>
    simp only [checkPath, Bool.and_eq_true] at check
    obtain ⟨⟨⟨_, shape⟩, linear⟩, rest⟩ := check
    have form := wrapper_form shape
    simp only [accesses, List.cons.injEq] at eq
    simp only [parentTrace, local_observations form s, local_observations form t, scalar_access shape, eq.1, pc]
    cases ops with
    | nil => rfl
    | cons j ops =>
      have l := form.next_pc (execute_live_before _ _ left)
        (execute_live_before (j :: ops) (step i s) left) (by simpa using linear)
      have r := form.next_pc (execute_live_before _ _ right)
        (execute_live_before (j :: ops) (step i t) right) (by simpa using linear)
      have next := l.trans ((congrArg (· + BitVec.ofNat 64 i.len) pc).trans r.symm)
      exact congrArg (List.cons _) (ih rest next left right eq.2)

def idle : Option (List DataAccess) := some []

def word (write : Bool) (p : Val) (i : Nat) : Option (List DataAccess) :=
  some [⟨write, p + BitVec.ofNat 64 i, 8⟩]

theorem idle_allowed (a : Authority) : Allowed a idle := ⟨[], rfl, by simp⟩

theorem word_allowed {p : Val} {i : Nat} {w : Bool}
    (grant : ∀ j < 8, canonical (p + BitVec.ofNat 64 (i + j)) = true ∧
      if w then a.writable (p + BitVec.ofNat 64 (i + j)) else a.readable (p + BitVec.ofNat 64 (i + j))) :
    Allowed a (word w p i) := by
  refine ⟨_, rfl, ?_⟩
  intro x hx
  have eq := List.mem_singleton.mp hx
  subst x
  rintro q ⟨j, lt, rfl⟩
  simpa only [BitVec.ofNat_add, BitVec.add_assoc] using grant j lt

theorem Grants.stackWord (g : Grants layout s a) (w : Bool) (i : Nat) (fit : i + 8 ≤ 816) :
    Allowed a (word w (frameSP s) i) := by
  apply word_allowed
  intro j lt
  have hit := caller_region_contains_offset _ g.stackRead.extent (1272 + (i+j))
    (by change 1272 + (i+j) < 2088; omega)
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, show (stack s).base + BitVec.ofNat 64 1272 = frameSP s by
    change frameSP s - 1272#64 + 1272#64 = _; bv_omega] at hit
  cases w
  · exact g.stackRead.read _ hit
  · exact g.stackWrite.write _ hit

theorem Grants.outputWord (g : Grants layout s a) (i : Nat) (fit : i + 8 ≤ 32) :
    Allowed a (word true (buffers s).keys i) := by
  apply word_allowed
  intro j lt
  exact g.output.write _ (caller_region_contains_offset _ g.output.extent (i+j)
    (by change i+j < 32; omega))

end Discv5.DeriveKeys.X86_64
