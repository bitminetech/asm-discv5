import ImportedProofs.Secp256k1PointMul.RISCV64.Entry
import ImportedProofs.Secp256k1PointDouble.RISCV64.EntryMemory

namespace Discv5.Imported.Secp256k1PointMul.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.X25519.Invert.RISCV64 (Op execute DataGrants observations copy_prefix)
open Crypto.RISCV64.Linked (Loaded Replay fragment_replay)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset allPerm_true_iff)
open Crypto.P256.ModPow.RISCV64 (copy_data allowed_after run_allowed_after)
open Secp256k1PointDouble.RISCV64
  (reserve reserve_stack save savedMemory savedBase spill_memory spill_stack spill_register spill_pc copy_pc)

set_option maxRecDepth 16000

theorem frame_base (s : CPU) : coreSP s = (stack s).base + 592#64 := by
  unfold coreSP stack privateBytes
  bv_omega

theorem saved_base (s : CPU) : savedBase s = (spill s).base := by
  unfold savedBase spill regionSlice
  rw [show s.reg 2 - 400#64 = coreSP s from rfl, frame_base, BitVec.add_assoc]
  rfl

theorem code_grants {base : Addr} {inv : Invocation base} {s : CPU}
    (perms : ∀ p, s.mem.perm p = inv.cpu.mem.perm p) (i : Image) :
    Crypto.Poly1305.RISCV64.CodeGrants ((familyAt base).bytes i) ((familyAt base).address i) s := by
  refine ⟨inv.codeAligned i, ?_⟩
  apply (allPerm_true_iff _ _ _ _).mpr
  intro off fit
  have executable := (Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm perms (·.x) _ _).trans (inv.codeExecutable i)
  exact (allPerm_true_iff _ _ _ _).mp executable off (by
    change off < Crypto.Keccak256.byteLength ((familyAt base).bytes i) + 2
    omega)

private theorem save_data (slots : List FrameSlot) (s : CPU)
    (granted : ∀ slot ∈ slots,
      (Access.write (s.reg 2 + BitVec.ofNat 64 (288 + 8 * slot.index)) .double).permitted s.mem = true) :
    DataGrants (slots.map save) s := by
  induction slots generalizing s with
  | nil => trivial
  | cons slot rest ih =>
    let op := save slot
    change ((op.accesses s).drop 1).all (Access.permitted s.mem) = true ∧
      DataGrants (rest.map save) (op.step s)
    refine ⟨?_, ih _ ?_⟩
    · change (Access.write (s.reg 2 + BitVec.ofNat 64 (288 + 8 * slot.index)) .double).permitted s.mem &&
          true = true
      exact Bool.and_eq_true_iff.mpr ⟨granted slot List.mem_cons_self, rfl⟩
    · intro next member
      change (Access.write (s.reg 2 + BitVec.ofNat 64 (288 + 8 * next.index)) .double).permitted
        (op.step s).mem = true
      exact allowed_after op s _ (granted _ (List.mem_cons_of_mem _ member))

theorem spill_grants {base : Addr} (inv : Invocation base) : DataGrants spillCode inv.cpu := by
  change DataGrants (reserve :: frameSlots.map save) inv.cpu
  refine ⟨rfl, save_data frameSlots (reserve.step inv.cpu) ?_⟩
  intro slot hit
  rw [reserve_stack, show (reserve.step inv.cpu).mem = inv.cpu.mem from rfl,
    show inv.cpu.reg 2 - 400#64 = coreSP inv.cpu from rfl, frame_base,
    BitVec.add_assoc, ← BitVec.ofNat_add]
  have fit := (by decide +kernel : ∀ sl ∈ frameSlots, sl.index < 13) slot hit
  exact inv.stackWrite.window _ (by omega) (by change 592 + (288 + 8 * slot.index) + 8 ≤ 992; omega)

def openedAt (s : CPU) := execute entrySetup (execute spillCode s)
def capturedAt (s : CPU) := execute captureCode (openedAt s)

structure Opened {base : Addr} (inv : Invocation base) (s : CPU) : Prop where
  pc : s.pc = base + 0x28#64
  stack : s.reg 2 = coreSP inv.cpu
  source : s.reg 12 = (source inv.cpu).base
  output : s.reg 9 = (destination inv.cpu).base
  scalar : s.reg 18 = (scalar inv.cpu).base
  modulus : s.reg 27 = (modulus base).base
  memory : s.mem = savedMemory inv.cpu

theorem open_replay {base : Addr} (inv : Invocation base) :
    Replay (familyAt base) inv.cpu (observations spillCode inv.cpu ++
      observations entrySetup (execute spillCode inv.cpu)) (openedAt inv.cpu) ∧ Opened inv (openedAt inv.cpu) := by
  let s := execute spillCode inv.cpu
  have pc : inv.cpu.pc = base + BitVec.ofNat 64 0 := by simpa only [BitVec.add_zero] using inv.pc
  have saveRun := fragment_replay spill_decodes pc inv.loaded (code_grants (inv := inv) (fun _ => rfl) .wrapper)
    (spill_grants inv)
  have setupPC : s.pc = base + 0x1c#64 := by rw [show s.pc = _ from spill_pc inv.cpu, inv.pc]
  have setupData : DataGrants entrySetup s := ⟨rfl, rfl, rfl, rfl, trivial⟩
  have start := fragment_replay setup_decodes setupPC (saveRun.keeps_code inv.loaded)
    (code_grants (inv := inv) saveRun.keeps_permissions .wrapper) setupData
  have e := setup_effect s
  refine ⟨saveRun.append start, ⟨?_, e.sp.trans (spill_stack _), e.source.trans (spill_register _ _ (by decide)),
    e.output.trans (spill_register _ _ (by decide)), e.scalar.trans (spill_register _ _ (by decide)), ?_,
    e.memory.trans (spill_memory _)⟩⟩
  · rw [show (openedAt inv.cpu).pc = _ from e.pc, setupPC, BitVec.add_assoc]
    rfl
  · rw [show (openedAt inv.cpu).reg 27 = _ from e.modulus, setupPC, BitVec.add_assoc]
    rfl

theorem open_frame {base : Addr} {inv : Invocation base} {s : CPU} (ready : Opened inv s)
    (p : Addr) (away : ¬(spill inv.cpu).Contains p) : s.mem.cells p = inv.cpu.mem.cells p := by
  have valid : (spill inv.cpu).Valid := regionSlice_valid _ _ _ (stack_valid inv) (by decide : 880 + 104 ≤ 992)
  have outside := caller_outside_delta _ valid p away
  rw [← saved_base] at outside
  rw [ready.memory, savedMemory]
  exact writeWords_outside _ _ _ _ _ outside

set_option linter.unusedSimpArgs false in
private theorem setup_platform (s : CPU) (r : Reg) (platform : r = 3#5 ∨ r = 4#5) :
    (execute entrySetup s).reg r = s.reg r := by
  rcases platform with h | h <;> rw [h] <;>
    simp (config := {decide := true}) [entrySetup, execute, Crypto.P256.ModPow.RISCV64.move,
      scalarOp, Crypto.X25519.Invert.RISCV64.scalar, Op.step, Crypto.AES128CTR.RISCV64.Op.step,
      Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance]

structure Captured {base : Addr} (inv : Invocation base) (s : CPU) : Prop where
  pc : s.pc = base + 0x70#64
  stack : s.reg 2 = coreSP inv.cpu
  output : s.reg 9 = (destination inv.cpu).base
  scalar : s.reg 18 = (scalar inv.cpu).base
  modulus : s.reg 27 = (modulus base).base
  values : ∀ i : Fin 3, ValueAt s.mem ((localRegion inv.cpu .base).base + BitVec.ofNat 64 (32 * i.val)) =
    ValueAt inv.cpu.mem ((source inv.cpu).base + BitVec.ofNat 64 (32 * i.val))
  frame : ∀ p, ¬(localRegion inv.cpu .base).Contains p → s.mem.cells p = (savedMemory inv.cpu).cells p
  platform : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → s.reg r = inv.cpu.reg r

set_option maxHeartbeats 1300000 in
theorem capture_replay {base : Addr} (inv : Invocation base) :
    Replay (familyAt base) inv.cpu (observations spillCode inv.cpu ++
      observations entrySetup (execute spillCode inv.cpu) ++ observations captureCode (openedAt inv.cpu))
      (capturedAt inv.cpu) ∧ Captured inv (capturedAt inv.cpu) := by
  let s := openedAt inv.cpu
  let t := capturedAt inv.cpu
  obtain ⟨opened, ready⟩ := open_replay inv
  have target : s.reg 2 + BitVec.ofNat 64 192 = (localRegion inv.cpu .base).base := by
    rw [ready.stack, local_base]
    rfl
  have separate : ∀ i < 12, ∀ j : Fin 8, 8 * 12 ≤
      (s.reg 12 + BitVec.ofNat 64 (0 + 8 * i) + BitVec.ofNat 64 j.val -
        (s.reg 2 + BitVec.ofNat 64 192)).toNat := by
    intro i hi j
    rw [ready.source, target]
    apply caller_outside_delta _ (local_valid (stack_valid inv) .base)
    intro hp
    have hw := local_inside (stack_valid inv) .base _ hp
    apply inv.stackInput _ ⟨hw, ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ inv.sourceValid _ (by
      change 0 + 8 * i + j.val < 96
      have := j.isLt
      omega)
  have copy := copy_prefix s 12 2 0 192 4 2 12 (by decide) (by decide) separate
  have grants : DataGrants captureCode s := by
    apply copy_data s 12 2 0 192 4 2 12 (by decide) (by decide)
    · intro i hi
      rw [ready.source]
      exact opened.keeps_access _ (inv.inputRead.window _ (by omega) (by change 0 + 8 * i + 8 ≤ 96; omega))
    · intro i hi
      rw [ready.stack, frame_base, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact opened.keeps_access _ (inv.stackWrite.window _ (by omega)
        (by change 592 + (192 + 8 * i) + 8 ≤ 992; omega))
  have run := fragment_replay capture_decodes ready.pc (opened.keeps_code inv.loaded)
    (code_grants (inv := inv) opened.keeps_permissions .wrapper) grants
  have pc : t.pc = base + 0x70#64 := by
    change (execute captureCode s).pc = _
    rw [captureCode, copy_pc _ _ _ _ _ _ _ _ (by decide), ready.pc, BitVec.add_assoc]
    rfl
  have memory := copy.memory
  change t.mem = _ at memory
  rw [target, ready.source] at memory
  have readSource (off : Nat) (fit : off + 8 ≤ 96) :
      s.mem.read64 ((source inv.cpu).base + BitVec.ofNat 64 off) =
        inv.cpu.mem.read64 ((source inv.cpu).base + BitVec.ofNat 64 off) := by
    apply Secp256k1PointAffine.RISCV64.read64_agree
    intro i hi
    apply open_frame ready
    intro hit
    have inStack : (stack inv.cpu).Contains ((source inv.cpu).base + BitVec.ofNat 64 off + BitVec.ofNat 64 i) :=
      regionSlice_inside _ _ _ (stack_valid inv) (by decide : 880 + 104 ≤ 992) _ hit
    apply inv.stackInput _ ⟨inStack, ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ inv.sourceValid _ (by change off + i < 96; omega)
  refine ⟨opened.append run, ⟨pc, (copy.regs _ (by decide)).trans ready.stack,
    (copy.regs _ (by decide)).trans ready.output, (copy.regs _ (by decide)).trans ready.scalar,
    (copy.regs _ (by decide)).trans ready.modulus, ?_, ?_, ?_⟩⟩
  · intro i
    have copied := Secp256k1PointDouble.RISCV64.copied_value memory (4 * i.val) (by have := i.isLt; omega)
    have bytes : 8 * (4 * i.val) = 32 * i.val := by omega
    rw [bytes, Nat.zero_add] at copied
    change ValueAt t.mem ((localRegion inv.cpu .base).base + BitVec.ofNat 64 (32 * i.val)) = _
    rw [show ValueAt t.mem ((localRegion inv.cpu .base).base + BitVec.ofNat 64 (32 * i.val)) = _ from copied]
    have word (j : Nat) (hj : j < 4) :
        s.mem.read64 ((source inv.cpu).base + BitVec.ofNat 64 (32 * i.val) + BitVec.ofNat 64 (8 * j)) =
        inv.cpu.mem.read64 ((source inv.cpu).base + BitVec.ofNat 64 (32 * i.val) + BitVec.ofNat 64 (8 * j)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact readSource _ (by have := i.isLt; omega)
    change (Crypto.P256.ModAdd.RISCV64.readLimbs s.mem _).value = _
    unfold ValueAt Secp256k1PointDouble.RISCV64.ValueAt Crypto.P256.ModAdd.RISCV64.readLimbs
    rw [readSource _ (by have := i.isLt; omega), word 1 (by decide), word 2 (by decide), word 3 (by decide)]
  · intro p apart
    change t.mem.cells p = _
    rw [memory, ← ready.memory]
    exact writeWords_outside _ _ _ _ _ (caller_outside_delta _ (local_valid (stack_valid inv) .base) p apart)
  · intro r hr
    have noTemp : r ≠ 5#5 := by rcases hr with h | h <;> rw [h] <;> decide
    have noSP : r ≠ 2#5 := by rcases hr with h | h <;> rw [h] <;> decide
    exact (copy.regs r noTemp).trans ((setup_platform _ r hr).trans (spill_register _ _ noSP))

theorem Captured.outside {base : Addr} {inv : Invocation base} {s : CPU} (c : Captured inv s)
    (p : Addr) (away : ¬(RISCV64.stack inv.cpu).Contains p) : s.mem.cells p = inv.cpu.mem.cells p := by
  refine (c.frame p (fun h => away (local_inside (stack_valid inv) _ p h))).trans ?_
  have valid : (spill inv.cpu).Valid := regionSlice_valid _ _ _ (stack_valid inv) (by decide : 880 + 104 ≤ 992)
  have awaySpill : ¬(spill inv.cpu).Contains p := fun h => away
    (regionSlice_inside _ _ _ (stack_valid inv) (by decide : 880 + 104 ≤ 992) p h)
  have dist := caller_outside_delta _ valid p awaySpill
  rw [← saved_base] at dist
  exact writeWords_outside _ _ _ _ _ dist

end Discv5.Imported.Secp256k1PointMul.RISCV64
