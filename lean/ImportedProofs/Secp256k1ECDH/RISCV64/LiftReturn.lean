import ImportedProofs.Secp256k1ECDH.RISCV64.LiftEntry
import ImportedProofs.Secp256k1Decompress.Reference

namespace Discv5.Imported.Secp256k1ECDH.RISCV64

open Crypto.RISCV64 (CPU Addr Access memoryEvent)
open Crypto.RISCV64.Linked (Replay)
open Crypto.Baseline (CallAccess)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm frameSlot)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.P256.ModPow.RISCV64 (read_limbs_of_agreement read_word_of_agreement)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Kzg.FrFromDigest (digestWords decodeWord)
open AES128GHASH.RV64 (octets)
open Secp256k1LiftX (prime sqrtExponent ProjectivePoint liftX montgomeryPoint)
open Secp256k1LiftX.RISCV64 (Constants FieldSlot multiplierConfig fetchRegion representedInput tagInput
  coordinateInput scope stackAt outputAt outputPoint stepBound serial_with_access)

def inputTag (s : CPU) : Nat := (s.mem.read8 (s.reg 10)).toNat
def inputX (s : CPU) : Nat := (digestWords s.mem (s.reg 10 + 1#64)).value

structure LiftTable (s : CPU) : Prop where
  modulus : (readLimbs s.mem (s.pc + 0x2758#64)).value = prime
  inverse : (s.mem.read64 (s.pc + 0x2778#64)).toNat = 0xd838091dd2253531
  r2 : (readLimbs s.mem (s.pc + 0x27a0#64)).value = 0x1000007a2000e90a1
  seven : (readLimbs s.mem (s.pc + 0x2888#64)).value = 0x700001ab7
  one : (readLimbs s.mem (s.pc + 0x2780#64)).value = 0x1000003d1
  exponent : (readLimbs s.mem (s.pc + 0x28c8#64)).value = sqrtExponent

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
attribute [local irreducible] liftState

theorem Entry.lift_constants {s : CPU} (h : Entry s) (table : LiftTable s) :
    Constants (liftState s) := by
  have limbs (offset : Nat) (fits : offset + 32 ≤ 0x28e8) :
      readLimbs (liftState s).mem (s.pc + BitVec.ofNat 64 offset) =
        readLimbs s.mem (s.pc + BitVec.ofNat 64 offset) :=
    read_limbs_of_agreement _ _ (regionSlice (linked s) offset 32)
      (regionSlice_valid _ _ _ h.imageRead.extent fits) (by change 32 ≤ 32; decide)
      (fun p hit => h.lift_image_cells p (regionSlice_inside _ _ _ h.imageRead.extent fits p hit))
  have inverse := read_word_of_agreement _ _ (linked s) h.imageRead.extent
    h.lift_image_cells 0x2778 (by change 0x2778 + 8 ≤ 0x28e8; decide)
  constructor
  · unfold multiplierConfig Secp256k1LiftX.RISCV64.imageAt regionSlice
    rw [(lift_entry s).pc, BitVec.add_assoc]
    exact (congrArg (·.value) (limbs 0x2758 (by decide))).trans table.modulus
  · unfold multiplierConfig Secp256k1LiftX.RISCV64.imageAt regionSlice
    rw [(lift_entry s).pc, BitVec.add_assoc, BitVec.add_assoc]
    exact (congrArg BitVec.toNat inverse).trans table.inverse
  · unfold FieldSlot.contents FieldSlot.region Secp256k1LiftX.RISCV64.imageAt regionSlice
    change (readLimbs (liftState s).mem ((liftState s).pc + 0x10b0#64)).value = _
    rw [(lift_entry s).pc, BitVec.add_assoc]
    exact (congrArg (·.value) (limbs 0x27a0 (by decide))).trans table.r2
  · unfold FieldSlot.contents FieldSlot.region Secp256k1LiftX.RISCV64.imageAt regionSlice
    change (readLimbs (liftState s).mem ((liftState s).pc + 0x1198#64)).value = _
    rw [(lift_entry s).pc, BitVec.add_assoc]
    exact (congrArg (·.value) (limbs 0x2888 (by decide))).trans table.seven
  · unfold FieldSlot.contents FieldSlot.region Secp256k1LiftX.RISCV64.imageAt regionSlice
    change (readLimbs (liftState s).mem ((liftState s).pc + 0x1090#64)).value = _
    rw [(lift_entry s).pc, BitVec.add_assoc]
    exact (congrArg (·.value) (limbs 0x2780 (by decide))).trans table.one
  · unfold FieldSlot.contents FieldSlot.region Secp256k1LiftX.RISCV64.imageAt regionSlice
    change (readLimbs (liftState s).mem ((liftState s).pc + 0x11d8#64)).value = _
    rw [(lift_entry s).pc, BitVec.add_assoc]
    exact (congrArg (·.value) (limbs 0x28c8 (by decide))).trans table.exponent

private theorem Entry.lift_source_cells {s : CPU} (h : Entry s) (p : Addr) (hit : (source s).Contains p) :
    (liftState s).mem.cells p = s.mem.cells p :=
  h.lift_outside p (fun inside => h.stackInput p ⟨inside, hit⟩)

theorem Entry.lift_input {s : CPU} (h : Entry s) :
    (tagInput (liftState s)).toNat = inputTag s ∧ (coordinateInput (liftState s)).value = inputX s := by
  unfold tagInput coordinateInput inputTag inputX
  rw [(lift_entry s).input]
  have cells (n : Nat) (fits : n < 33) :
      (liftState s).mem.cells (s.reg 10 + BitVec.ofNat 64 n) = s.mem.cells (s.reg 10 + BitVec.ofNat 64 n) :=
    h.lift_source_cells _ (caller_region_contains_offset (source s) h.inputValid n fits)
  have tag := Secp256k1LiftX.RISCV64.read8_of_cells (cells 0 (by decide))
  simp only [BitVec.add_zero] at tag
  refine ⟨congrArg BitVec.toNat tag, ?_⟩
  have word (off : Nat) (fits : 1 + off + 8 ≤ 33) :
      decodeWord (liftState s).mem (s.reg 10 + 1#64 + BitVec.ofNat 64 off) =
        decodeWord s.mem (s.reg 10 + 1#64 + BitVec.ofNat 64 off) := by
    unfold decodeWord
    congr 2
    unfold octets
    apply List.map_congr_left
    intro j hit
    have bounded := List.mem_range.mp hit
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
    unfold Arm64.Memory.read8
    rw [cells (1 + off + j) (by omega)]
  have first := word 0 (by decide)
  simp only [BitVec.add_zero] at first
  unfold digestWords
  rw [first, word 8 (by decide), word 16 (by decide), word 24 (by decide)]

theorem Entry.lift_reference {s : CPU} (h : Entry s) : representedInput (liftState s) =
    (liftX (inputTag s) (inputX s)).map montgomeryPoint := by
  unfold representedInput
  rw [h.lift_input.1, h.lift_input.2]

structure LiftReturned (s t : CPU) : Prop where
  pc : t.pc = s.pc + 0x28#64
  sp : t.reg 2 = s.reg 2 - 400#64
  scalarKey : t.reg 9 = s.reg 11
  savedOutput : t.reg 18 = s.reg 12
  status : t.reg 10 = if (liftX (inputTag s) (inputX s)).isSome then 0#64 else 5#64
  point : ∀ p, liftX (inputTag s) (inputX s) = some p → outputPoint (liftState s) t = montgomeryPoint p
  frame : ∀ p, ¬ (stackAt (liftState s)).Contains p → ¬ (outputAt (liftState s)).Contains p →
    t.mem.cells p = (liftState s).mem.cells p

private theorem observation_count (ops : List Crypto.X25519.Invert.RISCV64.Op) (s : CPU) :
    (Crypto.X25519.Invert.RISCV64.observations ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons op rest ih => exact congrArg Nat.succ (ih (op.step s))

private theorem lift_events_count (s : CPU) : (liftEvents s).length = 19 := by
  unfold liftEvents
  simp only [List.length_append, observation_count]
  decide +kernel

private theorem option_map_status {α β : Type} (f : α → β) (o : Option α) :
    (o.map f).isSome = o.isSome := by cases o <;> rfl

private theorem return_properties (s child out : CPU) (called : LiftEntry s)
    (projection : child = liftState s)
    (reference : representedInput child = (liftX (inputTag s) (inputX s)).map montgomeryPoint)
    (result : Secp256k1LiftX.RISCV64.SerialResult child out) : LiftReturned s out := by
  have status := result.status
  rw [reference, option_map_status] at status
  have pc : out.pc = s.pc + 0x28#64 :=
    result.pc.trans ((congrArg (fun q : CPU => q.reg 1) projection).trans called.lr)
  have sp : out.reg 2 = s.reg 2 - 400#64 :=
    result.stack.trans ((congrArg (fun q : CPU => q.reg 2) projection).trans called.stack)
  have key : out.reg 9 = s.reg 11 :=
    (result.restored ⟨2, by decide⟩).trans
      ((congrArg (fun q : CPU => q.reg 9) projection).trans called.scalarKey)
  have saved : out.reg 18 = s.reg 12 :=
    (result.restored ⟨3, by decide⟩).trans
      ((congrArg (fun q : CPU => q.reg 18) projection).trans called.savedOutput)
  have point : ∀ p, liftX (inputTag s) (inputX s) = some p → outputPoint child out = montgomeryPoint p := by
    intro p valid
    apply result.validPoint
    rw [reference, valid]
    rfl
  exact ⟨pc, sp, key, saved, status, projection ▸ point, projection ▸ result.frame⟩

theorem lift_ready {s : CPU} (h : Entry s)
    (fetch : ∀ r, s.mem.canExec (fetchRegion (s.pc + 0x16f0#64) r).base
      (fetchRegion (s.pc + 0x16f0#64) r).bytes = true) :
    Secp256k1LiftX.RISCV64.EntryResources (liftState s) :=
  h.admit_lift (fun r => by
    rw [Arm64.Memory.canExec, allPerm_eq_of_perm h.lift_run.keeps_permissions, (lift_entry s).pc]
    exact fetch r)

private theorem lift_child {s : CPU} (h : Entry s) (table : LiftTable s)
    (resources : Secp256k1LiftX.RISCV64.EntryResources (liftState s)) :
    ∃ events out, Replay (liftImages s.pc) (liftState s) events out ∧
      Secp256k1LiftX.RISCV64.SerialResult (liftState s) out ∧ events.length ≤ stepBound := by
  obtain ⟨events, out, child, result, bound, _⟩ :=
    serial_with_access resources (h.lift_constants table)
  refine ⟨events, out, ?_, result, bound⟩
  unfold liftImages liftOffset
  rw [← (lift_entry s).pc]
  exact child

private theorem lift_join {s out : CPU} {events : List (List Access)} (h : Entry s)
    (child : Replay (liftImages s.pc) (liftState s) events out) :
    Replay (images s.pc) s (liftEvents s ++ events) out :=
  h.lift_run.append (lift_replay child)

def LiftTrace (s out : CPU) (events : List (List Access)) : Prop :=
  ∃ child, events = liftEvents s ++ child ∧
    Replay (liftImages s.pc) (liftState s) child out

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem Entry.lift_return {s : CPU} (h : Entry s) (table : LiftTable s)
    (fetch : ∀ r, s.mem.canExec (fetchRegion (s.pc + 0x16f0#64) r).base
      (fetchRegion (s.pc + 0x16f0#64) r).bytes = true) :
    ∃ out events, Replay (images s.pc) s events out ∧ LiftReturned s out ∧
      events.length ≤ stepBound + 19 ∧ LiftTrace s out events := by
  obtain ⟨events, out, child, result, bound⟩ := lift_child h table (lift_ready h fetch)
  refine ⟨out, liftEvents s ++ events, lift_join h child, return_properties s (liftState s) out (lift_entry s) rfl h.lift_reference result, ?_, ⟨events, rfl, child⟩⟩
  rw [List.length_append, lift_events_count]
  omega

end Discv5.Imported.Secp256k1ECDH.RISCV64
