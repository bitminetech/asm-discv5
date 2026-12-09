import Models.Discv5ShellClockARM64LinuxBoundary
import Proofs.Discv5ShellNowARM64LinuxMemory

namespace Discv5.ShellClock.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.ShellClock.RISCV64.Linux (RandomReply)
open Discv5.ShellSockaddr.ARM64 (Within)
open Discv5.Model.NodeRemove.ARM64 (write8_cell_other)
open Discv5.StoreBE.ARM64 (write8_perm)

def Frame (base : Address) (m n : Memory) : Prop :=
  (∀ a, ¬ Within base 32 a → n.cells a = m.cells a) ∧ ∀ a, n.perm a = m.perm a

private theorem writes_frame (base : Address) (m : Memory) (writes : List (UInt8 × Nat))
    (bounded : ∀ pair ∈ writes, pair.2 < 32) :
    Frame base m (writes.foldl (fun previous (byte, i) =>
      previous.write8 (base + BitVec.ofNat 64 i) byte.toBitVec) m) := by
  induction writes generalizing m with
  | nil => exact ⟨fun _ _ => rfl, fun _ => rfl⟩
  | cons head tail ih =>
    let addr := base + BitVec.ofNat 64 head.2
    let next := m.write8 addr head.1.toBitVec
    change Frame base m (tail.foldl (fun previous (byte, i) =>
      previous.write8 (base + BitVec.ofNat 64 i) byte.toBitVec) next)
    have frame := ih next (fun pair member => bounded pair (List.mem_cons_of_mem _ member))
    refine ⟨?_, fun a => (frame.2 a).trans (write8_perm _ _ _ _)⟩
    intro a outside
    have apart : a ≠ addr := fun h => outside ⟨head.2, bounded head (List.mem_cons_self ..), h⟩
    exact (frame.1 a outside).trans (write8_cell_other _ _ _ _ apart)

theorem random_memory_frame (reply : RandomReply) (base : Address) (m : Memory) :
    Frame base m (randomMemory reply m base) := by
  apply writes_frame
  rintro ⟨byte, i⟩ member
  have someByte : reply.bytes[i]? = some byte := List.mk_mem_zipIdx_iff_getElem?.mp member
  have lt := (List.getElem?_eq_some_iff.mp someByte).1
  have bounded := reply.bytesBounded
  omega

private theorem writable_nth {m : Memory} {base : Address} {n : Nat}
    (granted : m.canWrite base n = true) (i : Nat) (inside : i < n) :
    (m.perm (base + BitVec.ofNat 64 i)).w = true := by
  have pick := Discv5.Zero.ARM64.allPerm_split m base (fun p => p.w && !p.x) i (n - i)
  unfold Memory.canWrite at granted
  rw [show n = i + (n-i) by omega, pick] at granted
  have rest := (Bool.and_eq_true_iff.mp granted).2
  rw [show n-i = (n-i-1)+1 by omega, Memory.allPerm] at rest
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp rest).1).1

theorem random_restore_frozen (reply : RandomReply) (base : Address) (m : Memory)
    (grant : m.canWrite base 32 = true) :
    (⟨fun a => if (m.perm a).frozen then m.cells a else (randomMemory reply m base).cells a⟩ : Memory) =
      randomMemory reply m base := by
  apply congrArg Memory.mk
  funext a
  by_cases frozen : (m.perm a).frozen = true
  · rw [if_pos frozen]
    apply Eq.symm
    apply (random_memory_frame reply base m).1
    rintro ⟨i, inside, rfl⟩
    have writable := writable_nth grant i inside
    cases p : m.perm (base + BitVec.ofNat 64 i) with
    | none => simp [p] at writable
    | some perm =>
      have write : perm.w = true := by simpa [p] using writable
      simp [Perm.frozen, p, write] at frozen
  · exact if_neg frozen

theorem syscall_effect (base : Address) (reply : RandomReply) (s : State)
    (number : s.readReg64 (.gpr 8) = 278#64)
    (length : s.readReg64 .x1 = 32#64)
    (flags : s.readReg64 .x2 = 0#64)
    (lease : s.mem.canWrite (s.readReg64 .x0) 32 = true) :
    (program base reply).evalInst instructions[14]! s =
      ((s.setMem (randomMemory reply s.mem (s.readReg64 .x0))).writeReg64 .x0 reply.status).advancePC := by
  change evalSvc (randomBoundary reply) s = _
  unfold evalSvc
  rw [randomBoundary_valid reply s number length flags lease]
  change {((s.setMem (randomMemory reply s.mem (s.readReg64 .x0))).writeReg64 .x0 reply.status).advancePC with
      mem := ⟨fun a => if (s.mem.perm a).frozen then s.mem.cells a else
        (randomMemory reply s.mem (s.readReg64 .x0)).cells a⟩,
      tpidrEl0 := s.tpidrEl0, symtab := s.symtab} = _
  rw [random_restore_frozen reply (s.readReg64 .x0) s.mem lease]
  rfl

end Discv5.ShellClock.ARM64.Linux
