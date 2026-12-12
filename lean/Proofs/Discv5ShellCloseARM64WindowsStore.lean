import Proofs.Discv5ShellCloseARM64WindowsRestore
import Proofs.Discv5ActionARM64Scalar

namespace Discv5.ShellClose.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellClose.ARM64.MacOS (Writes write64_writes permitted_slice)
open Discv5.ShellNow.ARM64.System (sitePC site_succ)
open Discv5.ShellSockaddr.ARM64 (Within)
open Discv5.Bucket.ARM64 (write64_outside)

private abbrev CloseContext := Discv5.ShellClose.Windows.Context

def storeField (u : State) (field : Region) (word : Address) : State :=
  (u.setMem (u.mem.write64 field.base word)).advancePC

theorem storeRestoring {targets : ImportTargets} {c : CloseContext} {s u : State}
    (entry : Entry targets c s) (rest : Restoring s u) {field : Region}
    (member : field = socketField s ∨ field = lifecycleField s) (word : Address) :
    Restoring s (storeField u field word) := by
  have width : field.size = 8 := by rcases member with rfl | rfl <;> rfl
  have touches : Writes (allowedWrites s) u.mem (storeField u field word).mem := by
    apply (write64_writes u.mem field.base word).widen
    intro r one a within
    simp only [List.mem_singleton] at one
    subst r
    have allowed : field ∈ allowedWrites s := by
      rcases member with rfl | rfl <;> simp [allowedWrites]
    exact ⟨field, allowed, width.symm ▸ within⟩
  refine ⟨rest.writes.trans touches, ?_, rest.sp, rest.running, (rest.preserved.mem _).advance⟩
  intro i fits
  have atSaved : (frame s).Contains (saveBase s + BitVec.ofNat 64 i) :=
    frameContains s (entry.valid (frame s) (by simp)) ⟨i, fits, rfl⟩
  have outside : ¬ Within field.base 8 (saveBase s + BitVec.ofNat 64 i) := by
    intro inside
    exact entry.frameContextApart _ atSaved (writableContextContains entry member (width.symm ▸ inside))
  change (u.mem.write64 field.base word).cells _ = _
  rw [write64_outside _ _ _ _ outside]
  exact rest.saved i fits

theorem fieldWritable {targets : ImportTargets} {c : CloseContext} {s u : State}
    (entry : Entry targets c s) (written : Writes (allowedWrites s) s.mem u.mem)
    {field : Region} (member : field = socketField s ∨ field = lifecycleField s) :
    u.mem.canWrite field.base 8 = true := by
  rcases member with rfl | rfl
  · simpa only [BitVec.add_zero] using
      (permitted_slice written.2.1 _ _ (off := 0) (width := 8) (by decide : 0 + 8 ≤ 64)
        entry.contextWritable)
  · exact permitted_slice written.2.1 _ _ (off := 16) (width := 8) (by decide : 16 + 8 ≤ 64)
      entry.contextWritable

theorem executeStore {targets : ImportTargets} {c : CloseContext} {replies : Replies}
    {s u : State} (entry : Entry targets c s) (rest : Restoring s u)
    (site : Fin words.length) (reg : BitVec 5) (offset : Address) {field : Region}
    (member : field = socketField s ∨ field = lifecycleField s)
    (position : u.pc = sitePC s.pc site.val)
    (op : instructions[site.val]! = .str .X64 (.gpr reg) (.Offset (.gpr 19) offset))
    (address : u.readReg64 (.gpr 19) + offset = field.base) :
    CertifiedReplay s targets replies u [observe u instructions[site.val]!] []
      (storeField u field (u.readReg64 (.gpr reg))) := by
  apply executeMain entry rest.writes site position rest.running
  have grant : u.mem.canWrite (u.readReg64 (.gpr 19) + offset) 8 = true :=
    address ▸ fieldWritable entry rest.writes member
  rw [op]
  have step : (program s.pc).evalInst (.str .X64 (.gpr reg) (.Offset (.gpr 19) offset)) u =
      (u.setMem (u.mem.write64 (u.readReg64 (.gpr 19) + offset) (u.readReg64 (.gpr reg)))).advancePC :=
    Discv5.Action.ARM64.store_gpr s.pc u reg 19 offset grant
  rw [step, address]
  rfl

end Discv5.ShellClose.ARM64.Windows
