import ImportedProofs.Discv5PacketEncode.ARM64Ciphers
import Proofs.AES128GCMAE.ARMFrame
import Proofs.AES128CTR.ARM64PlatformFrame

namespace Discv5.PacketEncode.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (localInstruction extraScalar)
open Crypto.AES128CTR.ARM64
open Crypto.AES128GCMAE.ARM64 (write_width_frame imageAt)

set_option maxRecDepth 16000
set_option maxHeartbeats 3200000

/-- One scheduled local step, using the same store cases as the pinned AES-GCM
    serial frame proof. The peer may have changed unrelated cells before it. -/
private theorem local_frame (op : Instr) (allowed : localInstruction op = true) (s : State) (p : BitVec 64)
    (outside : ¬(observedAccessEvent (instructionObservation op s)).writes p) :
    (execute op s).mem.cells p = s.mem.cells p := by
  have byte (a : DataAccess) (member : a ∈ dataAccesses op s) (writing : a.write = true) :
      ¬∃ i, i < a.bytes ∧ p = a.address + BitVec.ofNat 64 i :=
    fun ⟨i, range, addr⟩ => outside ⟨a, member, writing, i, range, addr⟩
  cases op <;> simp only [localInstruction, extraScalar, permittedInstruction, Bool.false_or,
    Bool.false_eq_true] at allowed
  case str width rt addr =>
    have write := byte ⟨true, (evalAddrMode s addr).1, width.bytes⟩ (by simp [dataAccesses]) rfl
    simp only [execute, execInstWithSvc, execStr]
    repeat' split
    all_goals simp only [State.advancePC, State.setMem, State.setStatus, State.writeReg64]
    all_goals first | rfl | exact write_width_frame _ _ _ _ _ write
  case stp width rt1 rt2 addr =>
    have first := byte _ (locality_stp_first_member width rt1 rt2 addr s) rfl
    have second := byte _ (locality_stp_second_member width rt1 rt2 addr s) rfl
    cases width <;> simp only [pairSize, pairStep] at first second
    all_goals simp only [execute, execInstWithSvc, execStp]
    all_goals repeat' split
    all_goals simp only [State.advancePC, State.setMem, State.setStatus, State.writeReg64]
    all_goals first | rfl | exact (write_width_frame _ _ _ _ _ second).trans (write_width_frame _ _ _ _ _ first)
  all_goals simp only [execute, execInstWithSvc, execLdr, execLdp, execAddSubImm, execLogicalImm,
    execMoveWide, execBitfield, execLogicalShift, execAddSubShift, execAddSubExt, execDataProc1,
    execAddSubCarry, execDataProc3, execCondSelect]
  all_goals repeat' split
  all_goals rfl

variable {base : BitVec 64} {scope : BorrowScope} {env : BorrowEnvironment scope (fun _ => True)}
    {tick : Nat} {s out : State} {events : List InstructionObservation}

theorem mask_platform (run : CtrSchedule base env tick s events out) :
    RegisterFrame platformReserved s out := by
  induction run with
  | nil => exact .refl _ _
  | @step tick s out op routine rest _ _ site _ _ _ _ ih =>
    have peer : RegisterFrame platformReserved s (env.advance tick s) :=
      (RegisterFrame.refl _ _).of_projection (env.cpu tick s).symm
    exact peer.trans ((fetched_platform_frame (ctr_platform_image routine base) site).trans ih)

theorem mask_frame (run : CtrSchedule base env tick s events out)
    (p : BitVec 64) (stable : ∀ i t, (env.advance i t).mem.cells p = t.mem.cells p)
    (outside : ∀ e ∈ events, ¬(observedAccessEvent e).writes p) :
    out.mem.cells p = s.mem.cells p := by
  induction run with
  | nil => rfl
  | @step tick s out op routine rest allowed _ _ _ _ _ _ ih =>
    have head := outside _ List.mem_cons_self
    have frame : (execute op (env.advance tick s)).mem.cells p = (env.advance tick s).mem.cells p := by
      cases allowed with
      | localStep form => exact local_frame op form _ p head
      | call => rfl
    exact (ih (fun e h => outside e (.tail _ h))).trans (frame.trans (stable tick s))

theorem seal_frame (run : LinkedSchedule (imageAt base) env tick s events out)
    (p : BitVec 64) (stable : ∀ i t, (env.advance i t).mem.cells p = t.mem.cells p)
    (outside : ∀ e ∈ events, ¬(observedAccessEvent e).writes p) :
    out.mem.cells p = s.mem.cells p := by
  induction run with
  | nil => rfl
  | @step tick s out op routine rest allowed _ _ _ _ _ _ ih =>
    have head := outside _ List.mem_cons_self
    have frame : (execute op (env.advance tick s)).mem.cells p = (env.advance tick s).mem.cells p := by
      cases allowed with
      | localStep form => exact local_frame op form _ p head
      | call => rfl
      | pure effect => rw [effect.keepsMemory]
    exact (ih (fun e h => outside e (.tail _ h))).trans (frame.trans (stable tick s))

end Discv5.PacketEncode.ARM64
