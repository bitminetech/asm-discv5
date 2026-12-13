import ImportedProofs.Secp256k1PointMul.ARM64.ChildView

namespace Discv5.Imported.Secp256k1PointMul.ARM64

open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (localInstruction local_cases extraScalar)
open Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside stackRegion stackRegion_aligned)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Secp256k1PointDouble (montgomeryPoint)

-- The scalar read-grant transport is adapted from the pinned provider's
-- `Proofs/X25519/ARM64Readable.lean`.
theorem writeSized_readable (m : Arm64.Memory) (w : Arm64.MemWidth) (address value p : BitVec 64)
    (n : Nat) (read : m.canRead p n = true) : (m.writeSized w address value).canRead p n = true := by
  cases w
  all_goals simp only [Arm64.Memory.writeSized, Arm64.Memory.write16]
  all_goals first
    | exact canRead_write64 _ _ _ _ _ read
    | exact canRead_write32 _ _ _ _ _ read
    | exact canRead_write8 _ _ _ _ _ (canRead_write8 _ _ _ _ _ read)
    | exact canRead_write8 _ _ _ _ _ read

private theorem execStr_readable (width : Arm64.MemWidth) (register : Arm64.Reg)
    (mode : Arm64.AddrMode) (s : Arm64.State) (p : BitVec 64) (n : Nat) (read : s.mem.canRead p n = true) :
    (Arm64.execStr width register mode s).mem.canRead p n = true := by
  simp only [Arm64.execStr]
  repeat' split
  all_goals simp only [Arm64.State.advancePC, Arm64.State.setMem, Arm64.State.setStatus,
    Arm64.State.writeReg64]
  all_goals first | exact read | exact writeSized_readable _ _ _ _ _ _ read

private theorem execStp_readable (width : Arm64.RegWidth) (a b : Arm64.Reg)
    (mode : Arm64.AddrMode) (s : Arm64.State) (p : BitVec 64) (n : Nat) (read : s.mem.canRead p n = true) :
    (Arm64.execStp width a b mode s).mem.canRead p n = true := by
  simp only [Arm64.execStp]
  repeat' split
  all_goals simp only [Arm64.State.advancePC, Arm64.State.setMem, Arm64.State.setStatus,
    Arm64.State.writeReg64]
  all_goals first | exact read | exact writeSized_readable _ _ _ _ _ _ (writeSized_readable _ _ _ _ _ _ read)

theorem local_readable (i : Arm64.Instr) (allowed : localInstruction i = true) (s : Arm64.State)
    (p : BitVec 64) (n : Nat) (read : s.mem.canRead p n = true) :
    (execute i s).mem.canRead p n = true := by
  rcases local_cases allowed with ordinary | extra
  · cases i <;> simp only [permittedInstruction, Bool.false_eq_true] at ordinary
    case str size rt addr => exact execStr_readable size rt addr s p n read
    case stp width rt1 rt2 addr => exact execStp_readable width rt1 rt2 addr s p n read
    all_goals simp only [execute, Arm64.execInstWithSvc, Arm64.execLdr, Arm64.execLdp,
      Arm64.execAddSubImm, Arm64.execLogicalImm, Arm64.execMoveWide, Arm64.execBitfield,
      Arm64.execLogicalShift, Arm64.execAddSubShift, Arm64.execAddSubExt, Arm64.execDataProc1]
    all_goals repeat' split
    all_goals exact read
  · cases i <;> simp only [extraScalar, Bool.false_eq_true] at extra
    all_goals simp only [execute, Arm64.execInstWithSvc, Arm64.execAddSubCarry,
      Arm64.execDataProc3, Arm64.execCondSelect]
    all_goals repeat' split
    all_goals exact read

theorem linked_readable {I : Type} {images : I → Arm64.Program} {s t : Arm64.State}
    {events : List InstructionObservation} (walk : LinkedExecution images s events t)
    (p : Word) (n : Nat) (read : s.mem.canRead p n = true) :
    t.mem.canRead p n = true := by
  induction walk with
  | nil => exact read
  | step form running site fetched rest advance =>
    apply advance
    cases form with
    | localStep allowed => exact local_readable _ allowed _ p n read
    | call => exact read
    | pure effect => simpa only [effect.keepsMemory] using read

def coreSP (s : Arm64.State) : Word := s.sp - 384#64

structure Active {base : Word} (inv : Invocation base) (s : Arm64.State) : Prop where
  live : s.status = .Running
  stackAt : s.sp = coreSP inv.cpu
  loaded : ImagesLoaded base s.mem
  readonly : ∀ p, ¬(stack inv.cpu).Contains p → s.mem.cells p = inv.cpu.mem.cells p
  readable : ∀ p n, inv.cpu.mem.canRead p n = true → s.mem.canRead p n = true
  perms : ∀ p, s.mem.perm p = inv.cpu.mem.perm p

theorem Active.aligned {base : Word} {inv : Invocation base} {s : Arm64.State}
    (h : Active inv s) : s.spAligned = true := by
  change s.sp &&& 15#64 == 0#64
  apply beq_iff_eq.mpr
  rw [h.stackAt]
  exact Secp256k1PointDouble.ARM64.subtract_aligned _ _
    (beq_iff_eq.mp inv.stackAligned) (by decide)

theorem Active.read {base : Word} {inv : Invocation base} {s : Arm64.State}
    (h : Active inv s) {r : Region} (grant : Readable r inv.cpu.mem) : Readable r s.mem :=
  fun p member => h.readable p 1 (grant p member)

theorem Active.write {base : Word} {inv : Invocation base} {s : Arm64.State}
    (h : Active inv s) {r : Region} (grant : Writable r inv.cpu.mem) : Writable r s.mem := by
  intro p member
  simpa [Arm64.Memory.canWrite, Arm64.Memory.allPerm, h.perms] using grant p member

theorem Active.advance {base : Word} {inv : Invocation base} {s t : Arm64.State}
    {events : List InstructionObservation} (h : Active inv s)
    (run : LinkedExecution (images base) s events t) (live : t.status = .Running)
    (sp : t.sp = s.sp) (frame : ∀ p, ¬(stack inv.cpu).Contains p → t.mem.cells p = s.mem.cells p) :
    Active inv t :=
  ⟨live, sp.trans h.stackAt, loaded_after run h.loaded,
    fun p away => (frame p away).trans (h.readonly p away),
    fun p n read => linked_readable run p n (h.readable p n read),
    fun p => (run.keeps_permissions p).trans (h.perms p)⟩

theorem local_aligned {base : Word} (inv : Invocation base) (slot : Local) :
    (localRegion inv.cpu slot).base.toNat % 8 = 0 := by
  have align := stackRegion_aligned inv.cpu.sp privateBytes ?_ (by decide) inv.stackAvailable
  · have off : slot.offset % 16 = 0 := by cases slot <;> decide
    have eq : (localRegion inv.cpu slot).base = (stack inv.cpu).base + BitVec.ofNat 64 slot.offset := rfl
    rw [eq, BitVec.toNat_add, BitVec.toNat_ofNat]
    have bound : slot.offset < 2 ^ 64 := by cases slot <;> decide
    rw [Nat.mod_eq_of_lt bound]
    have valid := inv.stackValid
    change (stack inv.cpu).base.toNat + 928 ≤ 2 ^ 64 at valid
    have fit : slot.offset < 928 := by cases slot <;> decide
    rw [Nat.mod_eq_of_lt (by omega : (stack inv.cpu).base.toNat + slot.offset < 2 ^ 64)]
    change (stack inv.cpu).base.toNat % 16 = 0 at align
    omega
  · have bit := beq_iff_eq.mp inv.stackAligned
    have value := congrArg BitVec.toNat bit
    rw [BitVec.toNat_and, show (15#64).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod] at value
    exact value

@[simp] theorem value_view (scope : BorrowScope) (s : Arm64.State) (p : Word) :
    ValueAt (view scope s).mem p = ValueAt s.mem p := by
  simp only [view_mem, Secp256k1PointAdd.ARM64.ValueAt, readLimbs, restricted_read64]

@[simp] theorem point_view (scope : BorrowScope) (s : Arm64.State) (p : Word) :
    pointAt (view scope s).mem p = pointAt s.mem p := by
  simp only [Secp256k1PointAdd.ARM64.pointAt, value_view]

theorem value_equal {m n : Arm64.Memory} {r : Region} (valid : r.Valid) (off : Nat)
    (fits : off + 32 ≤ r.bytes) (same : ∀ p, r.Contains p → m.cells p = n.cells p) :
    ValueAt m (r.base + BitVec.ofNat 64 off) = ValueAt n (r.base + BitVec.ofNat 64 off) :=
  congrArg Crypto.P256.ModAdd.Words.value (Secp256k1PointAdd.ARM64.read_limbs_eq r valid off fits same)

theorem point_equal {m n : Arm64.Memory} {r : Region} (valid : r.Valid) (extent : r.bytes = 96)
    (same : ∀ p, r.Contains p → m.cells p = n.cells p) :
    pointAt m r.base = pointAt n r.base := by
  have xEq := value_equal valid 0 (by omega) same
  have yEq := value_equal valid 32 (by omega) same
  have zEq := value_equal valid 64 (by omega) same
  have xEq' : ValueAt m r.base = ValueAt n r.base := by simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using xEq
  change montgomeryPoint (ValueAt m r.base) (ValueAt m (r.base + 32#64))
    (ValueAt m (r.base + 64#64)) = _
  erw [xEq', yEq, zEq]
  rfl

end Discv5.Imported.Secp256k1PointMul.ARM64
