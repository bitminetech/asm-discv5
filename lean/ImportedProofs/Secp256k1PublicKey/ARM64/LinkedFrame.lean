import ImportedProofs.Secp256k1PublicKey.ARM64.MemoryFrame
import Proofs.ARM64.LinkedExecution
import Proofs.AES128CTR.ARM64PlatformFrame
import Proofs.HMACSHA256.RISCV64ShaEntry

namespace Discv5.Imported.Secp256k1PublicKey.ARM64

open Arm64 (Instr MemWidth State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution Operation)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (localInstruction local_cases extraScalar local_interleaving local_permissions)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)

private def OutsideWrites (op : Instr) (s : State) (p : Addr) : Prop :=
  ∀ a ∈ dataAccesses op s, a.write = true → ∀ i < a.bytes, p ≠ a.address + BitVec.ofNat 64 i

private theorem apart_delta {p q : Addr} {n : Nat} (h : ∀ i < n, p ≠ q + BitVec.ofNat 64 i) :
    n ≤ (p - q).toNat := by
  by_contra bad
  exact h ((p - q).toNat) (by omega) (by rw [BitVec.ofNat_toNat]; bv_omega)

private theorem write16_outside (m : Arm64.Memory) (p q v : Addr)
    (apart : ∀ i < 2, p ≠ q + BitVec.ofNat 64 i) :
    (m.write16 q (v.setWidth 16)).cells p = m.cells p := by
  have h0 := apart 0 (by decide)
  have h1 := apart 1 (by decide)
  simp only [BitVec.add_zero] at h0
  simp [Arm64.Memory.write16, cells_write8_outside, h0, h1]

private theorem write_sized_outside (m : Arm64.Memory) (w : MemWidth) (p q v : Addr)
    (apart : ∀ i < w.bytes, p ≠ q + BitVec.ofNat 64 i) :
    (m.writeSized w q v).cells p = m.cells p := by
  cases w
  · exact cells_write8_outside _ _ _ _ (by simpa using apart 0 (by decide))
  · exact write16_outside _ _ _ _ apart
  · exact write32_cells_outside _ _ _ _ (apart_delta apart)
  · exact write64_cells_outside _ _ _ _ (apart_delta apart)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 8000000 in
private theorem local_frame (op : Instr) (admitted : localInstruction op = true)
    (s : State) (p : Addr) (outside : OutsideWrites op s p) :
    (execute op s).mem.cells p = s.mem.cells p := by
  rcases local_cases admitted with allowed | extra
  · cases op <;> simp only [permittedInstruction, Bool.false_eq_true] at allowed
    case str size rt addr =>
      have apart := outside ⟨true, (Arm64.evalAddrMode s addr).1, size.bytes⟩ (by simp [dataAccesses]) rfl
      simp only [execute, Arm64.execInstWithSvc, Arm64.execStr]
      repeat' split
      all_goals first | rfl | exact write_sized_outside _ size p _ _ apart
    case stp width rt1 rt2 addr =>
      cases width
      all_goals
        have a := outside _ List.mem_cons_self rfl
        have b := outside _ (List.mem_cons_of_mem _ List.mem_cons_self) rfl
        simp only [execute, Arm64.execInstWithSvc, Arm64.execStp]
        repeat' split
        all_goals first
          | rfl
          | exact (write_sized_outside _ .W32 p _ _ b).trans (write_sized_outside _ .W32 p _ _ a)
          | exact (write_sized_outside _ .X64 p _ _ b).trans (write_sized_outside _ .X64 p _ _ a)
    all_goals
      simp only [execute, Arm64.execInstWithSvc, Arm64.execLdr, Arm64.execLdp, Arm64.execAddSubImm,
        Arm64.execLogicalImm, Arm64.execMoveWide, Arm64.execBitfield, Arm64.execLogicalShift,
        Arm64.execAddSubShift, Arm64.execAddSubExt, Arm64.execDataProc1]
      repeat' split
      all_goals rfl
  · cases op <;> simp only [extraScalar, Bool.false_eq_true] at extra
    all_goals
      simp only [execute, Arm64.execInstWithSvc, Arm64.execAddSubCarry, Arm64.execDataProc3, Arm64.execCondSelect]
      repeat' split
      all_goals rfl

theorem linked_frame {Image : Type} {image : Image → Arm64.Program} {s out : State} {events : List InstructionObservation}
    (run : LinkedExecution image s events out) {scope : BorrowScope} (rights : ScopedPermissions scope s.mem)
    (p : Addr) (shared : ¬ scope.exclusive p) : out.mem.cells p = s.mem.cells p := by
  induction run with
  | nil => rfl
  | @step s t op im events ok live site fetched rest ih =>
    have one : LinkedExecution image s [instructionObservation op s] (execute op s) :=
      .step ok live site fetched (.nil _ rest.first_running)
    have safe := one.borrowed_accesses rights _ List.mem_cons_self
    have outside : OutsideWrites op s p := by
      intro a used write i fit eq
      exact shared (safe.2.1 _ ⟨a, used, write, i, fit, eq⟩)
    have mem : (execute op s).mem.cells p = s.mem.cells p := by
      cases ok with
      | localStep allowed => exact local_frame _ allowed _ _ outside
      | call => rfl
      | pure effect => rw [effect.keepsMemory]
    exact (ih (rights.transport one.keeps_permissions)).trans mem

theorem linked_globals {Image : Type} {image : Image → Arm64.Program} {s out : State} {events : List InstructionObservation}
    (run : LinkedExecution image s events out) : GlobalTail out = GlobalTail s := by
  induction run with
  | nil => rfl
  | @step s t op im events ok live site fetched rest ih =>
    apply ih.trans
    cases ok with
    | localStep localOp =>
      exact (local_interleaving (fun _ => True) _ localOp s s rfl (fun _ _ => rfl)
        (fun _ _ _ _ => trivial) rest.first_running).2.2
    | call => rfl
    | pure effect => exact effect.keepsPlatform s

private theorem canRead_writeSized (width : Arm64.MemWidth) (m : Arm64.Memory)
    (dst val addr : Addr) (bytes : Nat) (ready : m.canRead addr bytes = true) :
    (m.writeSized width dst val).canRead addr bytes = true := by
  cases width
  · exact canRead_write8 _ _ _ _ _ ready
  · unfold Arm64.Memory.writeSized Arm64.Memory.write16
    exact canRead_write8 _ _ _ _ _ (canRead_write8 _ _ _ _ _ ready)
  · exact canRead_write32 _ _ _ _ _ ready
  · simp only [Arm64.Memory.writeSized]
    repeat' apply canRead_write8
    exact ready

private theorem str_readable (s : Arm64.State) (width : Arm64.MemWidth) (src : Arm64.Reg)
    (mode : Arm64.AddrMode) (p : Addr) (bytes : Nat) (ready : s.mem.canRead p bytes = true) :
    (execute (.str width src mode) s).mem.canRead p bytes = true := by
  simp only [execute, Arm64.execInstWithSvc, Arm64.execStr]
  repeat' split
  all_goals first | exact ready | exact canRead_writeSized _ _ _ _ _ _ ready

private theorem stp_readable (s : Arm64.State) (width : Arm64.Width) (src1 src2 : Arm64.Reg)
    (mode : Arm64.AddrMode) (p : Addr) (bytes : Nat) (ready : s.mem.canRead p bytes = true) :
    (execute (.stp width src1 src2 mode) s).mem.canRead p bytes = true := by
  simp only [execute, Arm64.execInstWithSvc, Arm64.execStp]
  repeat' split
  all_goals first
    | exact ready
    | exact canRead_writeSized .W32 _ _ _ _ _ (canRead_writeSized .W32 _ _ _ _ _ ready)
    | exact canRead_writeSized .X64 _ _ _ _ _ (canRead_writeSized .X64 _ _ _ _ _ ready)

set_option maxHeartbeats 5000000 in
private theorem local_readable (i : Arm64.Instr) (s : Arm64.State) (p : Addr) (bytes : Nat)
    (form : localInstruction i = true) (ready : s.mem.canRead p bytes = true) :
    (execute i s).mem.canRead p bytes = true := by
  cases i <;> simp only [localInstruction, permittedInstruction, extraScalar, Bool.or_false,
    Bool.false_or, Bool.false_eq_true] at form
  case str width src mode => exact str_readable s width src mode p bytes ready
  case stp width src1 src2 mode => exact stp_readable s width src1 src2 mode p bytes ready
  all_goals
    simp only [execute, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.execLogicalImm,
      Arm64.execMoveWide, Arm64.execBitfield, Arm64.execLogicalShift, Arm64.execAddSubShift,
      Arm64.execAddSubExt, Arm64.execDataProc1, Arm64.execLdr, Arm64.execLdp, Arm64.execAddSubCarry,
      Arm64.execDataProc3, Arm64.execCondSelect]
    repeat' split
    all_goals exact ready

theorem linked_read {Image : Type} {image : Image → Arm64.Program} {s out : State}
    {events : List InstructionObservation} (run : LinkedExecution image s events out)
    (p : Addr) (bytes : Nat) (ready : s.mem.canRead p bytes = true) :
    out.mem.canRead p bytes = true := by
  induction run with
  | nil => exact ready
  | @step s t op im events ok live site fetched rest ih =>
    apply ih
    cases ok with
    | localStep allowed => exact local_readable _ _ _ _ allowed ready
    | call => exact ready
    | pure effect => rw [effect.keepsMemory]; exact ready

theorem linked_write {Image : Type} {image : Image → Arm64.Program} {s out : State}
    {events : List InstructionObservation} (run : LinkedExecution image s events out) (p : Addr) (bytes : Nat) :
    out.mem.canWrite p bytes = s.mem.canWrite p bytes := by
  unfold Arm64.Memory.canWrite
  exact Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm run.keeps_permissions _ _ _

end Discv5.Imported.Secp256k1PublicKey.ARM64
