import Models.Discv5ShellClockARM64WindowsBoundary
import Proofs.Discv5ShellNowARM64LinuxMemory

namespace Discv5.ShellClock.ARM64.Windows

open Arm64 Discv5.Baseline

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

theorem random_memory_frame (reply : RandomCompletion) (base : Address) (m : Memory) :
    Frame base m (randomMemory reply m base) := by
  apply writes_frame
  rintro ⟨byte, i⟩ member
  have someByte : reply.bytes[i]? = some byte := List.mk_mem_zipIdx_iff_getElem?.mp member
  have lt := (List.getElem?_eq_some_iff.mp someByte).1
  have bounded := reply.bounded
  omega


end Discv5.ShellClock.ARM64.Windows
