import Proofs.Discv5DeriveKeysARM64Text

namespace Discv5.DeriveKeys.ARM64.Text

open Arm64 (State Instr Memory)
open Crypto.ARM64.Imported (InstructionObservation fetchMem_some_canExec allPerm_true_iff)
open Crypto.P256.ModPow.ARM64 (SystemFrame)
open Crypto.HMACSHA256.ARM64 (NativeExecution hmacLocal ScopedPermissions fetch_same_cells)
open Crypto.ChaCha20.ARM64 (execute)
open Discv5.Imported.Secp256k1ECDH.ARM64 (images fetched_platform)

set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

/-- In the scoped machine, every decodable executable word is supplied by
one of the linked images. Data and stack pages grant no instruction fetch. -/
def Resident (layout : LinkLayout) (s : State) (m : Memory) : Prop :=
  ∀ pc op, (program s.pc layout).fetchMem m pc = some op →
    (∃ b, (part layout s b).fetch pc = some op) ∨
    (∃ r, (images (ecdhBase layout s) r).fetch pc = some op)

variable {layout : LinkLayout} {s t u : State} {base : Address} {m n : Memory}

theorem Resident.keep (h : Resident layout s m)
    (same : ∀ p, n.perm p = m.perm p)
    (cells : ∀ p, (m.perm p).x = true → n.cells p = m.cells p) :
    Resident layout s n := by
  intro pc op got
  have enabled := fetchMem_some_canExec _ _ _ _ got
  apply h
  apply fetch_same_cells (s := {s with mem := n, pc := pc}) (t := {s with mem := m, pc := pc})
    rfl got
  intro j
  have on : (n.perm (pc + BitVec.ofNat 64 j.val)).x = true :=
    (allPerm_true_iff _ (·.x) pc 4).mp enabled j.val j.isLt
  rw [same] at on
  exact (cells _ on).symm

theorem Resident.loan {b : Setup} (h : Resident layout s s.mem)
    (g : Grants layout s) (e : Loan b layout s u) : Resident layout s u.mem := by
  apply h.keep e.progress.perm
  intro p rx
  apply e.outside
  intro hit
  have w := g.stackWrite.writes p hit
  simp [Arm64.Memory.canWrite, Arm64.Memory.allPerm, rx] at w

theorem Resident.hash {xs : List InstructionObservation}
    (h : Resident layout s u.mem) (run : NativeExecution base u xs t) : SystemFrame u t := by
  induction run with
  | nil => exact Crypto.AES128CTR.ARM64.RegisterFrame.refl _ _
  | @cons p op start last rest image ok live fetched tail ih =>
    have raw : (program s.pc layout).fetchMem start.mem start.pc = some op := by
      unfold Arm64.Program.fetchMem at fetched ⊢
      change (if false then none else _) = some op
      simp only [Bool.false_eq_true, if_false]
      split at fetched
      · contradiction
      · exact fetched
    have first : SystemFrame start (execute op start) := by
      rcases h _ _ raw with ⟨b, body⟩ | ⟨r, site⟩
      · exact frame body ok start
      · exact fetched_platform site start
    apply first.trans
    apply ih
    apply h.keep (Crypto.HMACSHA256.ARM64.hmac_permissions_preserved _ _ ok)
    intro q rx
    have rights : ScopedPermissions ⟨fun _ => True, fun a => (start.mem.perm a).x = false⟩ start.mem := by
      refine ⟨fun _ _ => .inl trivial, fun _ _ => .inl trivial, ?_⟩
      intro a write
      simpa only [Bool.not_eq_true'] using (Bool.and_eq_true_iff.mp write).2
    have access := (NativeExecution.cons image ok live fetched tail).borrowed_accesses
      rights _ List.mem_cons_self
    have localOp : Crypto.ARM64.Linked.Operation op := by
      simp only [hmacLocal, Bool.or_eq_true] at ok
      rcases ok with normal | extra
      · exact .localStep ((Bool.or_eq_true _ _).mpr (.inl normal))
      · cases op <;> simp only [Crypto.HMACSHA256.ARM64.hmacExtra, Bool.false_eq_true] at extra
        all_goals first | exact .call _ | exact .localStep ((Bool.or_eq_true _ _).mpr (.inr rfl))
    apply Discv5.MessageDecrypt.ARM64.operation_keeps_other_cells localOp
    intro write
    have off : (start.mem.perm q).x = false := access.2.1 _ write
    simp [rx] at off

end Discv5.DeriveKeys.ARM64.Text
