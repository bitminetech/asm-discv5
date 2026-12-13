import ImportedProofs.Secp256k1Decompress.RISCV64.Requirements
import ImportedProofs.Secp256k1Decompress.RISCV64.Public
import ImportedProofs.Secp256k1Decompress.RISCV64.UserReplay
import ImportedProofs.Discv5ReseedRISCV64.Trace
import Proofs.HMACSHA256.BorrowedNative

namespace Discv5.Imported.Secp256k1Decompress.RISCV64

open LeanRV64D
open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.RISCV64.Linked (Replay)
open Crypto.Baseline (AccessEvent CallAccess EnvironmentAccess)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.Keccak256 (byteLength)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Imported.Secp256k1PointAffine.RISCV64 (UserPeerTrace only_fetch)

private theorem no_prior_return_fetch {s t out : CPU} {events : List (List Access)} (h : Entry s)
    (path : Replay (images s.pc) t events out) :
    ∀ steps ∈ events, ∀ width, Access.fetch (s.reg 1) width ∉ steps := by
  induction path with
  | nil => simp
  | @step before after r op rest fetched _ _ ih =>
    intro steps member width continuation
    rcases List.mem_cons.mp member with rfl | later
    · obtain ⟨pc, _⟩ := only_fetch continuation
      have fetchedWithin := h.fetch_inside fetched
      rw [← pc] at fetchedWithin
      exact h.outLink fetchedWithin
    · exact ih steps later width continuation

private def idle (s : CPU) : MemorySchedule (scope s).protected where
  advance := fun _ cpu => cpu.mem
  preserves := fun _ _ _ _ => rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 9500000 in
theorem Call.run_user {base : Addr} (c : Call base) (env : Environment c)
    {events : List (List Access)} {serial : CPU}
    (path : Replay (images c.cpu.pc) c.cpu events serial) (pc : serial.pc = c.cpu.reg 1)
    (access : ∀ step ∈ events, ∀ a ∈ step, CallAccess (scope c.cpu) (memoryEvent a)) :
    ∃ out, NativeRun c env events out ∧ BorrowAgreement (scope c.cpu).protected serial out ∧
      ∀ step ∈ events, ∀ a ∈ step, ∀ granule ∈ nativeObservation a, CallAccess (scope c.cpu) (memoryEvent granule) := by
  have code := c.entry.geometry
  have within (r : Image) (i : Nat) (hi : i < byteLength ((images c.cpu.pc).bytes r)) :
      (scope c.cpu).protected ((images c.cpu.pc).address r + BitVec.ofNat 64 i) :=
    .inl (.inl (code.code_within r i (by change i < byteLength ((images c.cpu.pc).bytes r) + 2; omega)))
  have observed (p : Addr) (seen : c.layout.observed p) : (scope c.cpu).protected p := (c.covered p).mp seen
  obtain ⟨out, final, asts, traced, result, same, systems, frame, perm⟩ :=
    replay_in_user_mode path code.loaded (idle c.cpu) (fun _ _ _ => rfl) within
      (fun group member a included => within_scope (access group member a included)) (code.executable .decompress).align
      c.entry.fetch observed c.platform c.view (BorrowAgreement.refl _ _)
      (fun _ _ => rfl) (fun _ => rfl) (RAMFrame.refl _ _) 0 (peers env events.length) (by simp [peers])
  exact ⟨out, ⟨final, asts, traced, result, systems, frame, perm, same.pc.symm.trans pc,
    no_prior_return_fetch code path⟩, same, traced.native_loan observed access⟩

theorem baseline_equal : Crypto.Baseline.Stateless.Equal specification.requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨serial, events, path, effect, budget, access⟩ := c.entry.serial
    obtain ⟨out, native, same, reports⟩ := c.run_user env path effect.pc access
    refine ⟨out, events, native, budget, c.entry.peer_result effect same, ?_⟩
    intro e member a hit
    obtain ⟨nativeAccess, looked, rfl⟩ := List.mem_map.mp hit
    obtain ⟨logical, glanced, actual⟩ := List.mem_flatMap.mp looked
    exact reports e member logical glanced nativeAccess actual
  · intro base a b envA envB same _
    obtain ⟨events, first, second, p, q, pcP, pcQ, ownsP, ownsQ⟩ := same.serial a.entry b.entry
    obtain ⟨outA, runA, _⟩ := a.run_user envA p pcP ownsP
    obtain ⟨outB, runB, _⟩ := b.run_user envB q pcQ ownsQ
    exact ⟨outA, outB, events, events.length, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩
  · intro _ _ _ _ _ _ _ checked
    exact checked.1

end Discv5.Imported.Secp256k1Decompress.RISCV64

namespace RISCV64.crypto_secp256k1_decompress

theorem equal : Crypto.Baseline.Stateless.Equal requirements :=
  Discv5.Imported.Secp256k1Decompress.RISCV64.baseline_equal

end RISCV64.crypto_secp256k1_decompress
