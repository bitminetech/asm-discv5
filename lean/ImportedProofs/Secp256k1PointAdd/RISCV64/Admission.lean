import ImportedProofs.Secp256k1PointAdd.RISCV64.Locals
import ImportedProofs.Secp256k1PointAdd.RISCV64.ChildReplay

namespace Discv5.Imported.Secp256k1PointAdd.RISCV64

open Secp256k1PointDouble (Point FieldElement prime montgomeryPoint montgomeryDecode
  prime_positive prime_le_radix residue_reduced b3_reduced b3_decodes montgomery_residue Valid)

open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Loaded Replay)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.X25519.Invert.RISCV64 (execute)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.P256.ModPow.RISCV64 (Readable Writable)
open Crypto.P256.ModMul.RISCV64 (CallGrants Footprints resultRegion leftRegion rightRegion constantRegion stackRegion)
open ARM64 (SlotMap)

structure BodyState {base : Addr} (inv : Invocation base) (s : CPU) (atPC : Addr) : Prop where
  pc : s.pc = atPC
  pointers : Pointers inv s
  loaded : Loaded (familyAt base) s.mem
  permits : ∀ p, s.mem.perm p = inv.cpu.mem.perm p
  grants : ∀ a : Access, a.permitted inv.cpu.mem = true → a.permitted s.mem = true
  frame : ∀ p, ¬ (stack inv.cpu).Contains p → s.mem.cells p = inv.cpu.mem.cells p

theorem readable_transport {s t : CPU} {r : Region} (h : Readable s.mem r)
    (grants : ∀ a : Access, a.permitted s.mem = true → a.permitted t.mem = true) : Readable t.mem r where
  extent := h.extent
  aligned := h.aligned
  bytes p inside := by
    simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using
      grants (.read p .byte) (by simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using h.bytes p inside)

theorem writable_transport {s t : CPU} {r : Region} (h : Writable s.mem r)
    (grants : ∀ a : Access, a.permitted s.mem = true → a.permitted t.mem = true) : Writable t.mem r where
  extent := h.extent
  aligned := h.aligned
  bytes p inside := by
    simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using
      grants (.write p .byte) (by simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using h.bytes p inside)

def operandRegion (base : Addr) (s : CPU) : Operand → Region
  | .localSlot slot => slotRegion s slot
  | .b3 => b3 base

def childDataStack (s : CPU) := regionSlice (stack s) 0 32

theorem child_stack_base {base : Addr} {inv : Invocation base} {s : CPU}
    (p : Pointers inv s) : stackRegion s = childDataStack inv.cpu := by
  change Region.mk (s.reg 2 - 32#64) 32 = Region.mk ((inv.cpu.reg 2 - 592#64) + 0#64) 32
  rw [p.stack, BitVec.sub_sub, BitVec.add_zero]
  rfl

theorem result_region {base : Addr} {inv : Invocation base} {s t : CPU} {stage : Stage} {off : Nat}
    (p : Pointers inv s) (c : Called stage base off s t) :
    resultRegion t = slotRegion inv.cpu stage.result := by
  change Region.mk (t.reg 10) 32 = Region.mk (slotRegion inv.cpu stage.result).base 32
  rw [c.output, slot_base, p.stack]

theorem left_region {base : Addr} {inv : Invocation base} {s t : CPU} {stage : Stage} {off : Nat}
    (p : Pointers inv s) (c : Called stage base off s t) :
    leftRegion t = operandRegion base inv.cpu stage.left := by
  change Region.mk (t.reg 11) 32 = _
  rw [c.left, operand_region p]
  cases stage.left <;> rfl

theorem right_region {base : Addr} {inv : Invocation base} {s t : CPU} {stage : Stage} {off : Nat}
    (p : Pointers inv s) (c : Called stage base off s t) :
    rightRegion t = operandRegion base inv.cpu stage.right := by
  change Region.mk (t.reg 12) 32 = _
  rw [c.right, operand_region p]
  cases stage.right <;> rfl

theorem table_region {base : Addr} {inv : Invocation base} {s t : CPU} {stage : Stage} {off : Nat}
    (p : Pointers inv s) (c : Called stage base off s t) :
    constantRegion t = modulus base := by
  change Region.mk (t.reg 13) 40 = _
  rw [c.modulus, p.modulus]
  rfl

theorem Pointers.called {base : Addr} {inv : Invocation base} {s t : CPU} {stage : Stage} {off : Nat}
    (p : Pointers inv s) (c : Called stage base off s t) : Pointers inv t where
  stack := (c.retained 2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans p.stack
  output := (c.retained 9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans p.output
  b3 := (c.retained 26 (by decide) (by decide) (by decide) (by decide) (by decide)).trans p.b3
  modulus := (c.retained 27 (by decide) (by decide) (by decide) (by decide) (by decide)).trans p.modulus

theorem Pointers.after {base : Addr} {inv : Invocation base} {s t : CPU} {op : Operation}
    (p : Pointers inv s) (c : ChildEffect op s t) : Pointers inv t where
  stack := c.stack.trans p.stack
  output := c.outputPointer.trans p.output
  b3 := c.constantPointer.trans p.b3
  modulus := c.modulusPointer.trans p.modulus

theorem child_grants {base : Addr} {inv : Invocation base} {s t : CPU} {stage : Stage} {off : Nat}
    (state : BodyState inv s s.pc) (c : Called stage base off s t) : CallGrants t := by
  have grants (a : Access) (h : a.permitted inv.cpu.mem = true) : a.permitted t.mem = true := by
    rw [c.memory]
    exact state.grants a h
  have src (operand : Operand) : Readable t.mem (operandRegion base inv.cpu operand) := by
    cases operand with
    | b3 => exact readable_transport inv.b3Read grants
    | localSlot slot =>
      exact readable_transport (Secp256k1PointAffine.RISCV64.Readable.slice inv.stackRead
        (32 + slot.offset) 32 (slot_aligned slot) (Nat.le_trans (slot_fit slot) (by decide : 480 ≤ 592))) grants
  have result : Writable t.mem (slotRegion inv.cpu stage.result) :=
    writable_transport (Secp256k1PointAffine.RISCV64.Writable.slice inv.stackWrite _ _
      (slot_aligned stage.result) (Nat.le_trans (slot_fit stage.result) (by decide : 480 ≤ 592))) grants
  have savedR : Readable t.mem (childDataStack inv.cpu) :=
    readable_transport (Secp256k1PointAffine.RISCV64.Readable.slice inv.stackRead 0 32 (by decide) (by decide : 0 + 32 ≤ 592)) grants
  have savedW : Writable t.mem (childDataStack inv.cpu) :=
    writable_transport (Secp256k1PointAffine.RISCV64.Writable.slice inv.stackWrite 0 32 (by decide) (by decide : 0 + 32 ≤ 592)) grants
  have table := readable_transport inv.modulusRead grants
  have left : Readable t.mem (leftRegion t) := by rw [left_region state.pointers c]; exact src _
  have right : Readable t.mem (rightRegion t) := by rw [right_region state.pointers c]; exact src _
  have constants : Readable t.mem (constantRegion t) := by rw [table_region state.pointers c]; exact table
  have out : Writable t.mem (resultRegion t) := by rw [result_region state.pointers c]; exact result
  have read : Readable t.mem (stackRegion t) := by rw [child_stack_base (state.pointers.called c)]; exact savedR
  have write : Writable t.mem (stackRegion t) := by rw [child_stack_base (state.pointers.called c)]; exact savedW
  exact ⟨left.window, right.window, constants.window, out.window, read.window, write.window⟩

theorem code_grants {base : Addr} {inv : Invocation base} {s : CPU}
    (perms : ∀ p, s.mem.perm p = inv.cpu.mem.perm p) (image : Image) :
    CodeGrants ((familyAt base).bytes image) ((familyAt base).address image) s := by
  refine ⟨inv.codeAligned image, ?_⟩
  apply (allPerm_true_iff _ _ _ _).mpr
  intro off fit
  have executable := (allPerm_eq_of_perm perms (·.x) _ _).trans (inv.codeExecutable image)
  exact (allPerm_true_iff _ _ _ _).mp executable off (by
    change off < byteLength (imageBytes image) at fit
    change off < byteLength (imageBytes image) + 2
    omega)

end Discv5.Imported.Secp256k1PointAdd.RISCV64
