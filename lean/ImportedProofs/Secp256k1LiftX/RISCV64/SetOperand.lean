import ImportedProofs.Secp256k1LiftX.RISCV64.CheckCandidate
import ImportedProofs.Secp256k1LiftX.RISCV64.ReturnFrame
import ImportedProofs.Secp256k1LiftX.RISCV64.Parity

namespace Discv5.Imported.Secp256k1LiftX.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.P256.ModPow.RISCV64 (run read_limbs_of_agreement)
open Crypto.X25519.Invert.RISCV64 (observations DataGrants)

inductive OperandSetup
  | one | zero

def OperandSetup.site : OperandSetup → WriteSite
  | .one => .one
  | .zero => .zero

def OperandSetup.offset : OperandSetup → Nat
  | .one => 336
  | .zero => 368

def OperandSetup.words : OperandSetup → Words
  | .one => ⟨1, 0, 0, 0⟩
  | .zero => ⟨0, 0, 0, 0⟩

def OperandSetup.after (op : OperandSetup) (before : CPU) : CPU := run op.site.code before

structure OperandSet (op : OperandSetup) (s before : CPU) (events : List (List Access)) : Prop where
  state : WorkingState s (op.after before) (events ++ observations op.site.code before)
  pc : (op.after before).pc = before.pc + op.site.next
  parity : (op.after before).reg 19 = before.reg 19
  value : (FieldSlot.work op.offset).contents s (op.after before) = op.words
  cells : ∀ p, ¬ (FieldSlot.region s (.work op.offset)).Contains p →
    (op.after before).mem.cells p = before.mem.cells p

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4200000 in
theorem WorkingState.set_operand {s t : CPU} {events : List (List Access)} (w : WorkingState s t events)
    (c : EntryResources s) (op : OperandSetup) (site : t.pc = s.pc + BitVec.ofNat 64 op.site.offset) :
    OperandSet op s t events := by
  have size : op.site.extent ≤ 192 := by cases op <;> decide
  have saved : op.offset + 32 ≤ 400 := by cases op <;> decide
  have valid := regionSlice_valid (stackAt s) op.offset 32 c.stackRead.extent (by change _ ≤ 512; omega)
  have grants : Crypto.P256.ModAdd.RISCV64.SizedWindows op.site.extent op.site.readBases op.site.writeBases t := by
    constructor
    · cases op <;> simp [OperandSetup.site, WriteSite.readBases]
    · intro reg member i aligned fits
      have eq : reg = 2 := by
        cases op <;> simpa [OperandSetup.site, WriteSite.writeBases] using member
      subst reg
      rw [w.stack, ← stackAddress]
      exact w.replay.keeps_access _ (c.stackWrite.window _ (by omega) (by change _ ≤ 512; omega))
  have replay := op.site.replay site (c.ready.after w.replay) grants
  have effect := op.site.register_effect t
  have localOnly : op.site ≠ .result := by cases op <;> decide
  have memory := op.site.workspace_effect t localOnly
  have eq : (op.after t).mem = Crypto.P256.ModAdd.RISCV64.writeLimbs t.mem
      (FieldSlot.region s (.work op.offset)).base op.words := by
    change (run op.site.code t).mem = _
    rw [memory]
    cases op
    · change Crypto.P256.ModAdd.RISCV64.writeLimbs t.mem (t.reg 2 + 128#64) _ = _
      rw [w.stack, ← stackAddress s 128]
      rfl
    · change Crypto.P256.ModAdd.RISCV64.writeLimbs t.mem (t.reg 2 + 160#64) _ = _
      rw [w.stack, ← stackAddress s 160]
      rfl
  have outside (p) (away : ¬ (FieldSlot.region s (.work op.offset)).Contains p) :
      (op.after t).mem.cells p = t.mem.cells p := by
    rw [eq]
    exact read_limbs_outside _ _ valid rfl _ _ away
  refine ⟨⟨w.replay.append replay, effect.stack.trans w.stack, effect.output.trans w.output,
    effect.modulus.trans w.pool, ?_, ?_, ?_⟩, effect.pc, effect.parity, ?_, outside⟩
  · intro p stack out
    exact (outside p (fun h => stack (regionSlice_inside _ _ _ c.stackRead.extent
      (by change _ ≤ 512; omega) p h))).trans (w.cells p stack out)
  · intro _ p stack out
    exact (outside p (fun h => stack (regionSlice_inside _ _ _ c.stackRead.extent
      (by change _ ≤ 512; omega) p h))).trans (w.beforePublication rfl p stack out)
  · intro p save
    exact (outside p (fun h => regionSlices_disjoint _ op.offset 32 400 104 c.stackRead.extent saved
      (by change 504 ≤ 512; decide) p ⟨h, save⟩)).trans (w.saved p save)
  · unfold FieldSlot.contents
    rw [eq, read_written]

theorem OperandSet.keeps_slot {s t : CPU} {events : List (List Access)} {op : OperandSetup}
    (o : OperandSet op s t events) (slot : FieldSlot) (valid : (slot.region s).Valid)
    (apart : (FieldSlot.region s (.work op.offset)).Disjoint (slot.region s)) :
    slot.contents s (op.after t) = slot.contents s t := by
  apply read_limbs_of_agreement _ _ _ valid (by cases slot <;> change 32 ≤ 32 <;> decide)
  intro p hit
  exact o.cells p (fun changed => apart p ⟨changed, hit⟩)

end Discv5.Imported.Secp256k1LiftX.RISCV64
