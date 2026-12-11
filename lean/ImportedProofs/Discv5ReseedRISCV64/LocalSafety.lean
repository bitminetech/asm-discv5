import ImportedProofs.Discv5ReseedRISCV64.Fragments

namespace Discv5.Reseed.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (allPerm_true_iff address_reconstruct cells_write8_outside
  write32_cells_outside write64_cells_outside canRead_write8 canRead_write32 canRead_write64)
open Discv5.LoadBE.RISCV64 (Site)

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

theorem step_preserves_permission (i : Instruction) (s : CPU) (access : Access)
    (h : access.permitted s.mem = true) : access.permitted (i.step s).mem = true := by
  rcases i with ⟨op, size⟩
  cases op
  case store w src r off =>
    cases access with
    | fetch p n =>
      simpa only [Access.permitted, permitted_step_exec] using h
    | write p k =>
      cases w <;> simpa [Access.permitted, Instruction.step, Width.store, Arm64.Memory.canWrite,
        Arm64.Memory.write32, Arm64.Memory.write64] using h
    | read p k =>
      simp only [Access.permitted, Bool.and_eq_true] at h ⊢
      refine ⟨h.1, ?_⟩
      cases w
      · exact canRead_write8 _ _ _ _ _ h.2
      · exact canRead_write32 _ _ _ _ _ h.2
      · exact canRead_write64 _ _ _ _ _ h.2
  case branch => simp only [Instruction.step]; split <;> exact h
  all_goals exact h

theorem store_outside (w : Width) (m : Memory) (a p v : Addr)
    (apart : w.bytes ≤ (p-a).toNat) : (w.store m a v).cells p = m.cells p := by
  cases w with
  | byte =>
    apply cells_write8_outside
    intro same
    subst p
    simp [Width.bytes] at apart
  | word => exact write32_cells_outside _ _ _ _ apart
  | double => exact write64_cells_outside _ _ _ _ apart

theorem store_preserves_executable {m : Memory} {a p : Addr} {w : Width}
    (execute : (m.perm p).x = true) (write : m.canWrite a w.bytes = true) (value : Addr) :
    (w.store m a value).read8 p = m.read8 p := by
  unfold Arm64.Memory.read8
  rw [store_outside]
  by_contra excluded
  have bound : (p-a).toNat < w.bytes := by omega
  have cell := (allPerm_true_iff m (fun rights => rights.w && !rights.x) _ _).mp write _ bound
  rw [address_reconstruct a p, execute] at cell
  simp at cell

theorem no_local_image_write {which : LinkedImage} {base : Addr}
    (i : Instruction) (s : CPU)
    (loaded : WrapperLoaded which base s.mem)
    (executable : s.mem.canExec base (image which).length = true)
    (authority : ∀ a ∈ i.op.accesses s, a.permitted s.mem = true) :
    WrapperLoaded which base (i.step s).mem := by
  intro j within
  have cell := (allPerm_true_iff s.mem (·.x) _ _).mp executable j within
  rcases i with ⟨op, width⟩
  cases op
  case store w src r off =>
    have allowed := authority (.write (s.reg r + off) w) (by simp [Op.accesses])
    simp only [Access.permitted, Bool.and_eq_true] at allowed
    have write := allowed.2
    exact (store_preserves_executable cell write (s.reg src)).trans (loaded j within)
  case branch => simp only [Instruction.step]; split <;> exact loaded j within
  all_goals exact loaded j within

def dataTrace : List Instruction → CPU → List Access
  | [], _ => []
  | i :: tail, s => i.op.accesses s ++ dataTrace tail (i.step s)

theorem dataTrace_append (xs ys : List Instruction) (s : CPU) :
    dataTrace (xs ++ ys) s = dataTrace xs s ++ dataTrace ys (run xs s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons i tail ih =>
    change i.op.accesses s ++ dataTrace (tail ++ ys) (i.step s) =
      (i.op.accesses s ++ dataTrace tail (i.step s)) ++ dataTrace ys (run tail (i.step s))
    rw [ih, List.append_assoc]

theorem LocalAccesses.of_trace {which : LinkedImage} {base : Addr} {s : CPU}
    {start finish : Nat} {block : List Site}
    (order : follows start block finish)
    (loaded : WrapperLoaded which base s.mem)
    (executable : s.mem.canExec base (image which).length = true)
    (allowed : ∀ a ∈ dataTrace (block.filterMap projectedInstruction) s,
      a.permitted s.mem = true) : LocalAccesses which base s block := by
  induction block generalizing s start with
  | nil => exact .nil s
  | cons site tail ih =>
    obtain ⟨_, valid, next⟩ := order
    obtain ⟨op, projected, _, _⟩ := linear_projection site valid
    let i : Instruction := ⟨op, site.encoding.width⟩
    have effects : (site :: tail).filterMap projectedInstruction = i :: tail.filterMap projectedInstruction := by
      simp [projectedInstruction, projected, i]
    rw [effects, dataTrace] at allowed
    have here : ∀ a ∈ op.accesses s, a.permitted s.mem = true :=
      fun a member => allowed a (List.mem_append_left _ member)
    have there : ∀ a ∈ dataTrace (tail.filterMap projectedInstruction) (i.step s),
        a.permitted (i.step s).mem = true := by
      intro a member
      exact step_preserves_permission i s a (allowed a (List.mem_append_right _ member))
    refine .cons projected loaded executable here (ih next ?_ ?_ there)
    · exact no_local_image_write i s loaded executable here
    · exact (permitted_step_exec i s _ _).trans executable

end Discv5.Reseed.RISCV64
