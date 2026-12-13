import ImportedProofs.Secp256k1Verify.RISCV64.AffineAdmission
import ImportedProofs.Secp256k1PointAffine.RISCV64.Scheduled
import ImportedProofs.Secp256k1PointAffine.RISCV64.Bounds

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.X25519.Invert.RISCV64 (observations)
open Discv5.Imported.Secp256k1PointAffine.RISCV64 (AffineResult serial_actual stepBound WrapperEntry Sequence wrapperView)

set_option maxRecDepth 18000
set_option maxHeartbeats 9000000

attribute [local irreducible] Site.calledState

def AffineInnerTrace (u : CPU) (events : List (List Access)) : Prop :=
  ∃ c : WrapperEntry (Site.normalize.calledState u),
    ∃ seq : Sequence (wrapperView (Site.normalize.calledState u)),
      seq.Pointers ∧ events = observations Site.normalize.path u ++ seq.trace c.scoped

theorem CallableEntry.affine_child {s u : CPU} {pre : List (List Access)} (c : CallableEntry s)
    (past : Replay (images s.pc) s pre u)
    (pc : u.pc = s.pc + BitVec.ofNat 64 Site.normalize.argumentOffset)
    (sp : u.reg 2 = s.reg 2 - 944#64)
    (values : AffineValues (Site.normalize.calledState u)) :
    ∃ out events, Replay (images s.pc) u events out ∧
      AffineResult (Site.normalize.calledState u) out ∧ out.pc = s.pc + 0x652#64 ∧
      out.reg 2 = u.reg 2 ∧ events.length ≤ 3 + stepBound ∧ AffineInnerTrace u events := by
  obtain ⟨enter, arguments⟩ := c.geometry.linked_child_entry .normalize past pc
  have child := c.affine_admission (past.append enter) sp arguments values
  obtain ⟨steps, pointers, out, replay, result, _⟩ := serial_actual child
  have relink : Replay (affineImages s.pc) (Site.normalize.calledState u) (steps.trace child.scoped) out := by
    simpa only [arguments.pc, affineImages] using replay
  have count (ops : List Crypto.X25519.Invert.RISCV64.Op) (x : CPU) :
      (observations ops x).length = ops.length := by
    induction ops generalizing x with
    | nil => rfl
    | cons first rest ih => simp only [observations, List.length_cons, ih]
  refine ⟨out, _, enter.append (affine_replay relink), result, result.pc.trans arguments.link,
    result.sp.trans arguments.stack, ?_, ⟨child,steps,pointers,rfl⟩⟩
  rw [List.length_append, count]
  exact Nat.add_le_add (by decide +kernel) (steps.trace_bound child.scoped)

end Discv5.Imported.Secp256k1Verify.RISCV64
