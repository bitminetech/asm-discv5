import ImportedProofs.Secp256k1PublicKey.ARM64.Serial
import ImportedProofs.Secp256k1PublicKey.ARM64.EntryMemory
import ImportedProofs.Secp256k1PublicKey.ARM64.FPCR

namespace Discv5.Imported.Secp256k1PublicKey.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Imported (InstructionObservation CPUProjection locality_state_of_projection locality_overlay_read64
  caller_region_contains_offset observedAccessEvent)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.CallFrame (State)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions savedRegister)

private theorem fetch_inside {prog : Arm64.Program} {pc : BitVec 64} {op : Arm64.Instr}
    (valid : (text prog).Valid) (fetched : prog.fetch pc = some op) : (text prog).Contains pc := by
  let off := (pc - prog.base).toNat
  have inside : off < prog.code.length := by
    by_contra outside
    have dropped : prog.code.drop off = [] := List.drop_eq_nil_of_le (Nat.le_of_not_gt outside)
    unfold Arm64.Program.fetch Arm64.Program.readWordOff at fetched
    change (if (prog.externAt? pc).isSome then none else
      (if off % 4 ≠ 0 then none else match prog.code.drop off with
        | b0 :: b1 :: b2 :: b3 :: _ => some (b3 ++ b2 ++ b1 ++ b0)
        | _ => none).bind Arm64.decode) = some op at fetched
    rw [dropped] at fetched
    split at fetched
    · contradiction
    · split at fetched <;> contradiction
  have restore : (text prog).base + BitVec.ofNat 64 off = pc := by
    change prog.base + BitVec.ofNat 64 (pc - prog.base).toNat = pc
    rw [BitVec.ofNat_toNat]
    bv_omega
  rw [← restore]
  exact caller_region_contains_offset _ valid off inside

theorem before_return {base continuation : BitVec 64} {s t : Arm64.State}
    {events : List InstructionObservation} (run : LinkedExecution (images base) s events t)
    (valid : ∀ i, (text (images base i)).Valid)
    (outside : ∀ i, ¬ (text (images base i)).Contains continuation) :
    ∀ e ∈ events, e.pc ≠ continuation := by
  induction run with
  | nil => simp
  | @step before _ _ i _ _ _ site _ _ ih =>
    intro e member
    rcases List.mem_cons.mp member with rfl | tail
    · intro hit
      change before.pc = continuation at hit
      exact outside i (hit ▸ fetch_inside (valid i) site)
    · exact ih _ tail

theorem compressed_agreement {m n : Arm64.Memory} {out : BitVec 64}
    (cells : ∀ i : Fin 33, m.cells (out + BitVec.ofNat 64 i.val) = n.cells (out + BitVec.ofNat 64 i.val)) :
    compressedAt m out = compressedAt n out := by
  have tag := cells ⟨0, by decide⟩
  simp only [BitVec.add_zero] at tag
  unfold compressedAt
  congr 1
  · simp only [Arm64.Memory.read8, tag]
  · apply congrArg List.ofFn
    funext i
    have fit : 1 + i.val < 33 := by have := i.isLt; omega
    have octet := cells ⟨1 + i.val, fit⟩
    have address : out + BitVec.ofNat 64 (1 + i.val) =
        out + 1#64 + BitVec.ofNat 64 i.val := by simp [BitVec.ofNat_add, BitVec.add_assoc]
    change m.cells (out + BitVec.ofNat 64 (1 + i.val)) =
      n.cells (out + BitVec.ofNat 64 (1 + i.val)) at octet
    rw [address] at octet
    simp only [privateBytesAt, Arm64.Memory.read8, octet]

structure ScheduledReturn (scope : BorrowScope) (s serial out : State) : Prop where
  fpcr : out.fpcr = s.fpcr
  pc : out.cpu.pc = serial.cpu.pc
  running : out.cpu.status = serial.cpu.status
  stack : out.cpu.sp = serial.cpu.sp
  registers : ∀ r, out.cpu.readReg64 r = serial.cpu.readReg64 r
  output : compressedAt out.cpu.mem (s.cpu.readReg64 .x1) =
    compressedAt serial.cpu.mem (s.cpu.readReg64 .x1)
  platform : ScalarRegisters s.cpu out.cpu
  readOnly : ∀ p, scope.protected p → ¬ scope.exclusive p → out.cpu.mem.cells p = s.cpu.mem.cells p

theorem schedule_return {base : BitVec 64} {scope : BorrowScope} {env : BorrowEnvironment scope (fun _ => True)}
    {s serial : State} {events : List InstructionObservation}
    (run : LinkedExecution (images base) s.cpu events serial.cpu)
    (permitted : ScopedPermissions scope s.cpu.mem)
    (output : ∀ i : Fin 33, scope.protected (s.cpu.readReg64 .x1 + BitVec.ofNat 64 i.val))
    (valid : ∀ i, (text (images base i)).Valid)
    (outside : ∀ i, ¬ (text (images base i)).Contains (s.cpu.readReg64 .lr)) (tick : Nat) :
    ∃ out, ScalarSchedule (base := base) env tick s events out ∧ ScheduledReturn scope s serial out ∧
      (∀ e ∈ events, e.pc ≠ s.cpu.readReg64 .lr) ∧
      (∀ e ∈ events, CallAccess scope (observedAccessEvent e)) := by
  obtain ⟨actual, scheduled, cpu, cells⟩ :=
    run.scheduled env permitted tick s.cpu rfl (fun _ _ => rfl)
  have pc := locality_state_of_projection serial.cpu actual cpu
  have registers (r : Arm64.Reg) : actual.readReg64 r = serial.cpu.readReg64 r :=
    (congrArg (fun t : Arm64.State => t.readReg64 r) pc).trans
      ((locality_overlay_read64 _ _ _).trans (by cases r <;> rfl))
  have serialPlatform := linked_scalar_registers run
  have samePlatform : ScalarRegisters serial.cpu actual :=
    ⟨(congrArg Arm64.State.vregs cpu).symm, (congrArg Arm64.State.fpsr cpu).symm,
     (congrArg Arm64.State.tpidrEl0 cpu).symm, registers .x18⟩
  have platform : ScalarRegisters s.cpu actual := samePlatform.after serialPlatform
  refine ⟨⟨actual, s.fpcr⟩, ?_, ⟨rfl, (congrArg Arm64.State.pc pc).trans rfl,
    (congrArg Arm64.State.status pc).trans rfl, (congrArg Arm64.State.sp pc).trans rfl, registers,
    compressed_agreement (fun i => (cells _ (output i)).symm), platform,
    fun p hold shared => (cells p hold).symm.trans (linked_frame run permitted p shared)⟩,
    before_return run valid outside, run.borrowed_accesses permitted⟩
  cases s
  exact lift_scalar_schedule scheduled _

end Discv5.Imported.Secp256k1PublicKey.ARM64
