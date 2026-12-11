import ImportedProofs.Discv5ReseedX86_64.TraceSpec
import ImportedProofs.Discv5ReseedX86_64.Fetch

namespace Discv5.Reseed.X86_64
open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_outside_delta)
set_option maxHeartbeats 2200000
set_option maxRecDepth 16384
set_option cbv.warning false

inductive PrepareOp where
  | push (reg : GPR) (len : Nat)
  | allocate
  | move (dst : GPR) (src : GPR)
  | header (offset value len : Nat)
  | load (src : GPR) (offset len : Nat)
  | store (offset : Nat)
  | lea

def PrepareOp.instr : PrepareOp → Instr
  | .push reg len => save reg len
  | .allocate => Discv5.Reseed.X86_64.allocate
  | .move dst src => Discv5.Reseed.X86_64.move dst src
  | .header offset value len => Discv5.Reseed.X86_64.header (BitVec.ofNat 64 offset) (BitVec.ofNat 64 value) len
  | .load src offset len => Discv5.Reseed.X86_64.load src (BitVec.ofNat 64 offset) len
  | .store offset => Discv5.Reseed.X86_64.store (BitVec.ofNat 64 offset)
  | .lea => Discv5.Reseed.X86_64.lea

def PrepareOp.consumed : PrepareOp → Nat
  | .push .. => 8
  | .allocate => 104
  | _ => 0

def PrepareOp.Valid (removed : Nat) : PrepareOp → Prop
  | .push .. => removed + 8 ≤ 152
  | .allocate => removed + 104 ≤ 152
  | .move dst _ => dst ≠ .rsp
  | .header offset .. | .store offset => offset + 8 ≤ removed ∧ removed ≤ 152
  | .load .. | .lea => True

def PrepareOp.ok (removed : Nat) : PrepareOp → Bool
  | .push .. => decide (removed + 8 ≤ 152)
  | .allocate => decide (removed + 104 ≤ 152)
  | .move dst _ => decide (dst ≠ .rsp)
  | .header offset .. | .store offset => decide (offset + 8 ≤ removed ∧ removed ≤ 152)
  | .load .. | .lea => true

theorem PrepareOp.valid_of_ok (op : PrepareOp) (removed : Nat) (ok : op.ok removed = true) :
    op.Valid removed := by
  cases op <;> simp_all [PrepareOp.ok, PrepareOp.Valid]

def prefixOps : List PrepareOp :=
  [.push .rbx 1, .push .rbp 1, .push .r12 2, .push .r13 2, .push .r14 2, .push .r15 2,
   .allocate, .move .rbx .rdi, .header 0 88 8, .header 8 24 9, .header 16 64 9,
   .load .rbx 112 4, .store 24, .load .rbx 120 4, .store 32, .load .rbx 128 7, .store 40,
   .load .rbx 136 7, .store 48, .load .rsi 0 3, .store 56, .load .rsi 8 4, .store 64,
   .load .rsi 16 4, .store 72, .load .rsi 24 4, .store 80, .move .rdi .rsp, .lea]

theorem prefix_instructions : prefixOps.map PrepareOp.instr = setupInstructions := by cbv

def prefixOffsets : Nat → List PrepareOp → List Nat
  | _, [] => []
  | pc, op :: rest => pc :: prefixOffsets (pc + op.instr.len) rest

def prefixOk : Nat → List PrepareOp → Bool
  | _, [] => true
  | down, op :: rest => op.ok down && prefixOk (down + op.consumed) rest

theorem prefix_offsets : prefixOffsets 0 prefixOps = offsets.take 29 := by decide
theorem prefix_ok : prefixOk 0 prefixOps = true := by decide

theorem push_address (orig : Cpu) (removed : Nat) (bound : removed + 8 ≤ 152) :
    orig.regs.get .rsp - BitVec.ofNat 64 removed - 8#64 =
      locals orig + BitVec.ofNat 64 (152 - (removed+8)) := by
  change orig.regs.get .rsp - BitVec.ofNat 64 removed - BitVec.ofNat 64 8 =
    orig.regs.get .rsp - BitVec.ofNat 64 152 + BitVec.ofNat 64 (152-(removed+8))
  rw [BitVec.sub_sub, ← BitVec.ofNat_add]
  have sum : removed + 8 + (152 - (removed+8)) = 152 := by omega
  have cast : 152#64 = BitVec.ofNat 64 (removed + 8) +
      BitVec.ofNat 64 (152-(removed+8)) := by
    rw [← BitVec.ofNat_add,sum]
  rw [cast, ← BitVec.sub_sub, BitVec.sub_add_cancel]

theorem slot_address (orig : Cpu) (removed offset : Nat) (bound : removed ≤ 152) :
    orig.regs.get .rsp - BitVec.ofNat 64 removed + BitVec.ofNat 64 offset =
      locals orig + BitVec.ofNat 64 (152-removed+offset) := by
  change orig.regs.get .rsp - BitVec.ofNat 64 removed + BitVec.ofNat 64 offset =
    orig.regs.get .rsp - BitVec.ofNat 64 152 + BitVec.ofNat 64 (152-removed+offset)
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  congr 1
  have sum : removed + (152-removed) = 152 := by omega
  have cast : 152#64 = BitVec.ofNat 64 removed + BitVec.ofNat 64 (152-removed) := by
    rw [← BitVec.ofNat_add,sum]
  rw [cast, ← BitVec.sub_sub, BitVec.sub_add_cancel]

attribute [local irreducible] Mem.readSize Mem.writeSize

theorem PrepareOp.transition (orig s : Cpu) (sp : s.regs.get .rsp = orig.regs.get .rsp - BitVec.ofNat 64 removed)
    (live : s.ms = none) (op : PrepareOp) (valid : op.Valid removed) :
    let next := X86.step op.instr s
    next.ms = none ∧ next.rip = s.rip + BitVec.ofNat 64 op.instr.len ∧
      next.regs.get .rsp = orig.regs.get .rsp - BitVec.ofNat 64 (removed + op.consumed) ∧
      (∀ p, 152 ≤ (p - locals orig).toNat → next.mem.read p = s.mem.read p) := by
  cases op with
  | push reg len =>
    simp only [PrepareOp.instr, PrepareOp.consumed, PrepareOp.Valid] at *
    rw [save_step s live]
    simp only [save, live, true_and, Regs.get_set_same]
    constructor
    · rw [sp, BitVec.sub_sub, BitVec.ofNat_add]
    · intro p outside
      rw [sp, push_address orig removed valid]
      exact local_write_outside _ _ _ _ _ (by omega) outside
  | allocate =>
    simp only [PrepareOp.instr, PrepareOp.consumed, PrepareOp.Valid] at *
    rw [allocate_step s live]
    simp only [Discv5.Reseed.X86_64.allocate, live, true_and, Regs.get_set_same]
    constructor
    · rw [sp, BitVec.sub_sub, BitVec.ofNat_add]
    · exact fun _ _ => True.intro
  | move dst src =>
    simp only [PrepareOp.instr, PrepareOp.consumed, PrepareOp.Valid] at *
    rw [move_step s live]
    simp [Discv5.Reseed.X86_64.move, live, valid, sp]
  | header offset value len =>
    simp only [PrepareOp.instr, PrepareOp.consumed, PrepareOp.Valid] at *
    rw [header_step s live]
    simp only [Discv5.Reseed.X86_64.header, live, true_and, Nat.add_zero, sp]
    intro p outside
    rw [slot_address orig removed offset valid.2]
    exact local_write_outside _ _ _ _ _ (by omega) outside
  | load src offset len =>
    simp only [PrepareOp.instr, PrepareOp.consumed]
    rw [load_step s live]
    simp [Discv5.Reseed.X86_64.load, live, sp]
  | store offset =>
    simp only [PrepareOp.instr, PrepareOp.consumed, PrepareOp.Valid] at *
    rw [store_step s live]
    simp only [Discv5.Reseed.X86_64.store, live, true_and, Nat.add_zero, sp]
    intro p outside
    rw [slot_address orig removed offset valid.2]
    exact local_write_outside _ _ _ _ _ (by omega) outside
  | lea =>
    simp only [PrepareOp.instr, PrepareOp.consumed]
    rw [lea_step s live]
    simp [Discv5.Reseed.X86_64.lea, live, sp]

end Discv5.Reseed.X86_64

namespace Discv5.Reseed.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (Event dataAccesses)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset caller_outside_delta)

def prefixEnd (pc : Nat) (ops : List PrepareOp) : Nat := ops.foldl (fun pc op => pc + op.instr.len) pc

theorem prefixEnd_ge (pc : Nat) (ops : List PrepareOp) : pc ≤ prefixEnd pc ops := by
  induction ops generalizing pc with
  | nil => rfl
  | cons op ops ih =>
    exact Nat.le_trans (Nat.le_add_right _ _) (ih _)

theorem prefix_end : prefixEnd 0 prefixOps = 127 := by decide

end Discv5.Reseed.X86_64
