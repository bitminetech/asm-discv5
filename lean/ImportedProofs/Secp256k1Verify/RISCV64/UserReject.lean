import ImportedProofs.Secp256k1Verify.RISCV64.Borrow
import ImportedProofs.Secp256k1Verify.RISCV64.UserReplay
import ImportedProofs.Discv5ReseedRISCV64.Trace
import Proofs.HMACSHA256.BorrowedNative

namespace Discv5.Imported.Secp256k1Verify.RISCV64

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

open Secp256k1LiftX (liftX)
open Crypto.HMACSHA256.RISCV64 (frameSlot)

structure Call (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  entry : CallableEntry cpu
  layout : TranslatedMemory
  ordinary : Addr → Prop
  machine : RegisterMachine
  covered : ∀ p, layout.observed p ↔ (scope cpu).protected p
  platform : PeerPlatform layout ordinary machine cpu
  view : VirtualState layout machine cpu

def Environment {base : Addr} (c : Call base) := Nat → Option (PeerWrite c.layout c.ordinary)

def peers {base : Addr} {c : Call base} (env : Environment c) (count : Nat) :=
  (List.range count).map env

def peerAccess {base : Addr} {c : Call base} (env : Environment c) (i : Nat) : AccessEvent where
  reads := fun _ => False
  writes := fun p => ∃ write, env i = some write ∧ c.layout.backing p = write.physical
  releases := fun _ => False
  changesProtection := fun _ => False

theorem peer_permitted {base : Addr} {c : Call base} (env : Environment c) (i : Nat) :
    EnvironmentAccess (scope c.cpu) (peerAccess env i) := by
  refine ⟨fun _ _ h => h, ?_, fun _ _ h => h, fun _ _ h => h⟩
  rintro p held ⟨write, _, overlaps⟩
  exact write.apart p ((c.covered p).mpr held) overlaps

def NativeRun {base : Addr} (c : Call base) (env : Environment c) (events : List (List Access)) (out : CPU) : Prop :=
  ∃ final instructions, UserPeerTrace c.layout c.ordinary c.machine (peers env events.length) events instructions final ∧
    VirtualState c.layout final out ∧ SystemRegistersAgree c.machine final ∧
    RAMFrame c.ordinary c.machine final ∧ SamePermission c.cpu out ∧ out.pc = c.cpu.reg 1 ∧
    (∀ step ∈ events, ∀ width, Access.fetch (c.cpu.reg 1) width ∉ step)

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
      (fun group member a included => within_scope (access group member a included)) (code.executable .verify).align
      c.entry.fetch observed c.platform c.view (BorrowAgreement.refl _ _)
      (fun _ _ => rfl) (fun _ => rfl) (RAMFrame.refl _ _) 0 (peers env events.length) (by simp [peers])
  exact ⟨out, ⟨final, asts, traced, result, systems, frame, perm, same.pc.symm.trans pc,
    no_prior_return_fetch code path⟩, same, traced.native_loan observed access⟩

set_option maxHeartbeats 9500000 in
theorem Call.rejected_in_user {base : Addr} (c : Call base) (env : Environment c)
    (invalid : liftX (inputTag c.cpu) (inputX c.cpu) = none) :
    ∃ events out, NativeRun c env events out ∧ out.reg 10 = 5#64 ∧ out.reg 2 = c.cpu.reg 2 ∧
      (∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register) ∧
      (∀ p, (scope c.cpu).protected p → ¬ (stack c.cpu).Contains p → out.mem.read8 p = c.cpu.mem.read8 p) ∧
      events.length ≤ Secp256k1LiftX.RISCV64.stepBound + 39 ∧
      ∀ e ∈ events, ∀ a ∈ e, ∀ granule ∈ nativeObservation a,
        CallAccess (scope c.cpu) (memoryEvent granule) := by
  obtain ⟨serial, events, path, pc, sp, saved, returned, frame, budget, access⟩ := c.entry.reject_serial invalid
  obtain ⟨out, run, agreement, granules⟩ := c.run_user env path pc access
  have reg (r : Crypto.RISCV64.Reg) : out.reg r = serial.reg r :=
    congrArg (fun gprs => (CPU.mk 0 gprs out.mem).reg r) agreement.registers.symm
  exact ⟨events, out, run, (reg _).trans returned, (reg _).trans sp, (fun i => (reg _).trans (saved i)),
    (fun p held outside => (Crypto.ARM64.Imported.read8_of_cell p (agreement.memory p held)).symm.trans
      (frame p outside)), budget, granules⟩

end Discv5.Imported.Secp256k1Verify.RISCV64
