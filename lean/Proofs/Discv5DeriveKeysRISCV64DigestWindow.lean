import Proofs.Discv5DeriveKeysRISCV64KeyRun

namespace Discv5.DeriveKeys.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerWrite PeerPlatform VirtualState SamePermission
  NativeEffects applyPeer applyPeer_sys applyPeer_frame applyPeer_view applyPeer_effects
  frame_widen nativeObservation nativeCopyObservation fetchGranules)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxHeartbeats 3500000
set_option maxRecDepth 30000

variable {s t u v : CPU} {layout : LinkLayout} {base : Addr}
  {m n out : RegisterMachine} {tick : Nat}

variable {w : World} {env : w.Environment} {xs ys : List (List Access)}

open Crypto.HMACSHA256 (Routine)
open Crypto.HMACSHA256.RISCV64 (ProgramExecution ProgramStep ShaCode shaAddress localBodies
  routineAddress allPerm_eq_of_perm)
open Discv5.Imported.HKDFExtract.RISCV64.User (LocalFetch SHAText)
open Discv5.Imported.HKDFExpand.RISCV64.User (LocalTextAuthority)
open Discv5.Reseed.RISCV64 (subExec)

open Crypto.ARM64.Imported (address_reconstruct allPerm_true_iff)

/-- The loader maps the final instruction fetch word, including padding. -/
structure DigestWindow (base : Addr) (s : CPU) : Prop where
  calls : ∀ r ∈ localBodies, s.mem.canExec (routineAddress base r) (r.image.size + 4) = true
  sha : s.mem.canExec (shaAddress base) (codeEnd + 4) = true

theorem DigestWindow.keep (h : DigestWindow base s) (perm : SamePermission s t) :
    DigestWindow base t :=
  ⟨fun r member => (allPerm_eq_of_perm (fun p => (perm p).symm) _ _ _).trans (h.calls r member),
    (allPerm_eq_of_perm (fun p => (perm p).symm) _ _ _).trans h.sha⟩

private theorem window_at {b : Addr} {size : Nat}
    (exec : s.mem.canExec b (size + 4) = true) (bound : (s.pc - b).toNat ≤ size) :
    s.mem.canExec s.pc 4 = true := by
  apply (allPerm_true_iff _ _ _ _).mpr
  intro i hi
  have ok := (allPerm_true_iff _ _ _ _).mp exec ((s.pc - b).toNat + i) (by omega)
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, address_reconstruct] at ok
  exact ok

theorem DigestWindow.text (window : DigestWindow base s)
    (code : ShaCode (shaAddress base) s.mem) : SHAText base s := by
  refine ⟨code.loaded, code.readonly, (allPerm_true_iff _ _ _ _).mpr ?_⟩
  intro i hi
  exact (allPerm_true_iff _ _ _ _).mp window.sha i (by omega)

theorem DigestWindow.atBody (window : DigestWindow base s) {r : Routine}
    {op : Crypto.HMACSHA256.RISCV64.Op} (linked : r ∈ localBodies)
    (fetched : r.fetch (Crypto.HMACSHA256.RISCV64.decodeAt r)
      Crypto.HMACSHA256.RISCV64.Op.width (routineAddress base r) s.pc s.mem.read8 = some op) :
    s.mem.canExec s.pc 4 = true := by
  have bound : (s.pc - routineAddress base r).toNat + op.width ≤ r.image.size :=
    (Crypto.HMACSHA256.RISCV64.linked_fetch_bytes _ _ _ _ fetched).2.1
  exact window_at (window.calls r linked) (by omega)

theorem DigestWindow.authority (window : DigestWindow base s)
    (live : Live w m s) (even : s.pc.toNat % 2 = 0) : LocalTextAuthority base w.memory m s := by
  intro r op linked fetched
  have grant := (w.platform.ram _ _ live.system live.rights live.frame live.view).1
  have exec := window.atBody linked fetched
  exact ⟨fun h => grant _ _ (.inr rfl) (by
      simpa [Discv5.RISCV64.LinuxRAM.word_aligned_of_toNat] using h) exec,
    fun _ => grant _ _ (.inl rfl) even (by simpa using subExec _ _ exec 0 (by decide)),
    fun _ _ => grant _ _ (.inl rfl) (Reseed.RISCV64.nextHalfEven _ even) (subExec _ _ exec 2 (by decide))⟩

private theorem scalar_pc (i : Instruction) (s : CPU) :
    ∀ p n, Access.fetch p n ∈ i.observations s → p = s.pc := by
  rcases i with ⟨op, bytes⟩
  cases op <;> simp [Instruction.observations, Op.accesses]

private theorem hmac_pc (op : Crypto.HMACSHA256.RISCV64.Op) (s : CPU) :
    ∀ p n, Access.fetch p n ∈ op.accesses s → p = s.pc := by
  cases op with
  | scalar i => exact scalar_pc i s
  | _ => simp [Crypto.HMACSHA256.RISCV64.Op.accesses]

private theorem sha_event {b : Addr} {event : List Access} {ret : Bool}
    (checked : checkedStep b s = some (t, event, ret)) :
    (∀ p n, Access.fetch p n ∈ event → p = s.pc) ∧ event.all (Access.permitted s.mem) = true := by
  unfold checkedStep at checked
  cases dec : fetched b s with
  | none => simp only [dec, reduceCtorEq] at checked
  | some i =>
    simp only [dec] at checked
    split at checked
    · rename_i permitted
      have same : i.observations s = event := congrArg (fun p => p.2.1) (Option.some.inj checked)
      rw [← same]
      exact ⟨scalar_pc i s, permitted⟩
    · contradiction

theorem DigestWindow.grants (window : DigestWindow base s)
    (code : ShaCode (shaAddress base) s.mem) {event : List Access}
    (step : ProgramStep base s event t) :
    s.pc.toNat % 2 = 0 ∧ s.mem.canExec s.pc 4 = true ∧ (∀ p n, Access.fetch p n ∈ event → p = s.pc) ∧
      event.all (Access.permitted s.mem) = true := by
  cases step with
  | hmac linked fetched permit =>
    have grant := List.all_eq_true.mp permit _ (List.mem_cons_self ..)
    exact ⟨beq_iff_eq.mp (Bool.and_eq_true_iff.mp grant).1,
      window.atBody linked fetched, hmac_pc _ _, permit⟩
  | sha checked =>
    obtain ⟨i, dec, _⟩ := sha_checked checked code
    obtain ⟨even,exec⟩ := Reseed.RISCV64.pathFetchPermission dec code.valid code.aligned
      (window.text code).executable
    exact ⟨even,exec,sha_event checked⟩

end Discv5.DeriveKeys.RISCV64
