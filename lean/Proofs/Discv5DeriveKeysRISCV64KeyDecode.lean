import ImportedProofs.Secp256k1LiftX.RISCV64.UserFetchWindow
import ImportedProofs.Secp256k1PointMul.RISCV64.UserCertificates
import ImportedProofs.Secp256k1PointMul.RISCV64.UserFetchWindow
import ImportedProofs.Secp256k1PointAffine.RISCV64.UserFetchWindow
import Proofs.Discv5DeriveKeysRISCV64KeyWindow

namespace Discv5.Imported.Secp256k1ECDH.RISCV64

open LeanRV64D
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort
open Crypto.RISCV64.Linked (Images Loaded Replay)
open Crypto.X25519.Invert.RISCV64 (Op)
open Crypto.Keccak256 (byteLength DecodedBytes CodeLoaded)
open Crypto.ARM64.Imported (address_reconstruct allPerm_true_iff)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxHeartbeats 4500000
set_option maxRecDepth 40000

variable {base : Addr} {s t u v : CPU} {op : Op} {off : Nat} {bytes : List (Array UInt8)}

open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)

private theorem core_project {width : Nat} {ast : instruction}
    (h : Crypto.X25519.Invert.RISCV64.callerInstruction (width, ast) = some op) :
    Secp256k1PublicKey.RISCV64.callerInstruction (width, ast) = some (.core op) := by
  unfold Secp256k1PublicKey.RISCV64.callerInstruction
  split
  · rename_i imm src dst eq
    change ast = _ at eq
    subst ast
    simp [Crypto.X25519.Invert.RISCV64.callerInstruction, aesInstruction, polyInstruction,
      chachaInstruction, expanded, hmacInstruction, shaInstruction, scalarOp, scalar] at h
  · rw [h]; rfl

private theorem padded_fetch (prog : Progress s t) (p : Addr) (n : Nat)
    (exec : s.mem.canExec p n = true) : t.mem.canExec p n = true :=
  (allPerm_eq_of_perm prog.perm (·.x) p n).trans exec

theorem main_can_run {r : Image} (h : Resources s) (prog : Progress s t)
    (padding : s.mem.canExec s.pc (byteLength instructions + 2) = true)
    (fetched : (images s.pc).fetch r t = some op) : CanRun t (.core op) := by
  cases r with
  | wrapper =>
    have place : s.pc + BitVec.ofNat 64 0 = s.pc := by simp
    apply first_section.canRun _ _ prog.wrapper (padded_fetch prog _ _ padding)
    · rw [place]
      exact ⟨fun _ => prog.loaded.bytes .wrapper, fun _ => prog.loaded.readOnly .wrapper⟩
    · rw [place]; exact fetched
  | lift r =>
    have cert := Secp256k1LiftX.RISCV64.user_certificates (liftBase s.pc)
    have exec := padded_fetch prog _ _ (h.liftFetch r)
    have base_aligned : (liftBase s.pc).toNat % 2 = 0 := by
      have := h.text.executable.align
      rw [liftBase, liftOffset, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    obtain ⟨even, allowed⟩ := Secp256k1LiftX.RISCV64.user_fetch_window (r := r) cert fetched
      base_aligned exec
    refine ⟨even, allowed, ?_⟩
    intro layout m view profile next authority data permit
    obtain ⟨ast, out, ran, decoded, after, sys, frame, effects⟩ :=
      Secp256k1LiftX.RISCV64.user_lift_step (r := r) (loaded_lift prog.loaded) view profile next
        authority data fetched even allowed permit
    exact ⟨ast, out, ran, core_project decoded, after, sys, frame, effects⟩
  | mul r =>
    have cert := Secp256k1PointMul.RISCV64.user_certificates (mulBase s.pc)
    have exec := padded_fetch prog _ _ (h.mulFetch r)
    obtain ⟨even, allowed⟩ := Secp256k1PointMul.RISCV64.user_fetch_window (r := r) cert fetched
      (h.entry.executable (.mul r)).align exec
    refine ⟨even, allowed, ?_⟩
    intro layout m view profile next authority data permit
    obtain ⟨ast, out, ran, decoded, after, sys, frame, effects⟩ :=
      Secp256k1PointMul.RISCV64.user_step (r := r) cert (loaded_mul prog.loaded) view profile next
        authority data fetched even allowed permit
    exact ⟨ast, out, ran, core_project decoded, after, sys, frame, effects⟩
  | affine r =>
    have cert := Secp256k1PointAffine.RISCV64.affine_user_certificates (affineBase s.pc)
    have exec := padded_fetch prog _ _ (h.affineFetch r)
    obtain ⟨even, allowed⟩ := Secp256k1PointAffine.RISCV64.user_fetch_window (r := r) cert fetched
      (h.entry.executable (.affine .wrapper)).align exec
    refine ⟨even, allowed, ?_⟩
    intro layout m view profile next authority data permit
    obtain ⟨ast, out, ran, decoded, after, sys, frame, effects⟩ :=
      Secp256k1PointAffine.RISCV64.user_affine_step (r := r) cert (loaded_affine prog.loaded) view profile next
        authority data fetched even allowed permit
    exact ⟨ast, out, ran, core_project decoded, after, sys, frame, effects⟩

end Discv5.Imported.Secp256k1ECDH.RISCV64
