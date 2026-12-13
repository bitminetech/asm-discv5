import ImportedProofs.Secp256k1PointAffine.RISCV64.PowerEntry
import Proofs.P256ModPow.RISCVFrameAccess

namespace Discv5.Imported.Secp256k1PointAffine.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.X25519.Invert.RISCV64 (Op DataGrants dataGrants_append)
open Crypto.P256.ModPow.RISCV64 (run spill spill_effect spill_data run_allowed_after allowed_after)
open Crypto.HMACSHA256.RISCV64 (enteredFrame enteredFrame_sp)

private theorem capture_plain : ∀ op ∈ capture, ∀ c : CPU, (op.accesses c).drop 1 = [] := by
  intro op hit c
  simp [capture] at hit
  rcases hit with h | h | h | h <;> subst op <;> rfl

private theorem arguments_plain : ∀ op ∈ arguments, ∀ c : CPU, (op.accesses c).drop 1 = [] := by
  intro op hit c
  simp [arguments] at hit
  rcases hit with h | h | h | h | h <;> subst op <;> rfl

set_option maxHeartbeats 2000000 in
private theorem one_data (s : CPU)
    (w32 : (Access.write (s.reg 2 + 32#64) .double).permitted s.mem = true)
    (w40 : (Access.write (s.reg 2 + 40#64) .double).permitted s.mem = true)
    (w48 : (Access.write (s.reg 2 + 48#64) .double).permitted s.mem = true)
    (w56 : (Access.write (s.reg 2 + 56#64) .double).permitted s.mem = true) :
    DataGrants writeOne s := by
  let a := (writeOne[0]'(by decide)).step s
  let b := (writeOne[1]'(by decide)).step a
  let c := (writeOne[2]'(by decide)).step b
  let d := (writeOne[3]'(by decide)).step c
  have sp : a.reg 2 = s.reg 2 := by
    change ((s.advance 2).put 5 1).reg 2 = s.reg 2
    rw [Crypto.RISCV64.reg_put]
    rfl
  have kept (s : CPU) (r : Crypto.RISCV64.Reg) (o : Nat) :
      ((Crypto.P256.ModPow.RISCV64.store r 2 o 2).step s).reg 2 = s.reg 2 := rfl
  have bSp : b.reg 2 = a.reg 2 := kept a 5 32
  have cSp : c.reg 2 = b.reg 2 := kept b 0 40
  have dSp : d.reg 2 = c.reg 2 := kept c 0 48
  refine ⟨rfl, ?_, ?_, ?_, ?_, trivial⟩
  · change ((Access.write (a.reg 2 + 32#64) .double).permitted a.mem && true) = true
    rw [sp, Bool.and_true]
    exact w32
  · change ((Access.write (b.reg 2 + 40#64) .double).permitted b.mem && true) = true
    rw [bSp, sp, Bool.and_true]
    exact allowed_after (writeOne[1]'(by decide)) a _ w40
  · change ((Access.write (c.reg 2 + 48#64) .double).permitted c.mem && true) = true
    rw [cSp, bSp, sp, Bool.and_true]
    exact allowed_after (writeOne[2]'(by decide)) b _ (allowed_after (writeOne[1]'(by decide)) a _ w48)
  · change ((Access.write (d.reg 2 + 56#64) .double).permitted d.mem && true) = true
    rw [dSp, cSp, bSp, sp, Bool.and_true]
    exact allowed_after (writeOne[3]'(by decide)) c _
      (allowed_after (writeOne[2]'(by decide)) b _ (allowed_after (writeOne[1]'(by decide)) a _ w56))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem entry_grants (s : CPU)
    (save : ∀ i : Fin 13,
      (Access.write (s.reg 2 - 176#64 + BitVec.ofNat 64 (64 + 8 * i.val)) .double).permitted s.mem = true)
    (one : ∀ i : Fin 4,
      (Access.write (s.reg 2 - 176#64 + BitVec.ofNat 64 (32 + 8 * i.val)) .double).permitted s.mem = true) :
    DataGrants entry s := by
  rw [entry_split, dataGrants_append, dataGrants_append, dataGrants_append]
  refine ⟨⟨⟨spill_data s save, plain_grants _ _ capture_plain⟩, ?_⟩, plain_grants _ _ arguments_plain⟩
  have execute_run : Crypto.X25519.Invert.RISCV64.execute (spill ++ capture) s = run capture (run spill s) := List.foldl_append
  rw [execute_run]
  let framed := run spill s
  let captured := run capture framed
  change DataGrants writeOne captured
  apply one_data
  all_goals
    have stack₁ : framed.reg 2 = s.reg 2 - 176#64 := by
      change (run spill s).reg 2 = _
      rw [spill_effect]
      exact enteredFrame_sp .entry s
    have stack₂ := (capture_effect framed).stack.trans stack₁
    change (Access.write (captured.reg 2 + _) .double).permitted captured.mem = true
    rw [stack₂]
    apply run_allowed_after capture framed
    apply run_allowed_after spill s
    first | exact one 0 | exact one 1 | exact one 2 | exact one 3

open Crypto.RISCV64.Linked (Loaded Replay fragment_replay)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Invert.RISCV64 (observations execute)

set_option maxRecDepth 16000 in
theorem entry_replay {base : Crypto.RISCV64.Addr} {s : CPU} (pc : s.pc = base)
    (image : Loaded (familyAt base) s.mem) (exec : CodeGrants instructions base s)
    (grants : DataGrants entry s) :
    Replay (familyAt base) s (observations (entry ++ [powerCall]) s) (powerEntry s) := by
  have call : DataGrants [powerCall] (execute entry s) := ⟨rfl, trivial⟩
  have granted : DataGrants (entry ++ [powerCall]) s := by
    rw [dataGrants_append]
    exact ⟨grants, call⟩
  rw [← power_entry_run]
  apply fragment_replay entry_checked _ image exec granted
  change s.pc = base + 0#64
  simpa using pc

end Discv5.Imported.Secp256k1PointAffine.RISCV64
