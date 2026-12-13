import ImportedProofs.Secp256k1PublicKey.ARM64.Replay
import ImportedProofs.Secp256k1PointMul.ARM64.FPCR

namespace Discv5.Imported.Secp256k1PublicKey.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.CallFrame (State ordinaryScalar)
open Crypto.ARM64.Linked (LinkedSchedule Operation Word)
open Crypto.ChaCha20.ARM64 (execute)

def isScalar (op : Arm64.Instr) : Bool :=
  Secp256k1PointMul.ARM64.imageScalar op || match op with
  | .tbz .. => true
  | _ => false

private def opAt (predicate : Arm64.Instr → Bool) (code : List (BitVec 8)) (index : Nat) : Bool :=
  (((({code := code} : Arm64.Program).readWordOff (4 * index)).bind Arm64.decode).map predicate).getD false

private theorem from_image {predicate : Arm64.Instr → Bool} {p : Arm64.Program} {pc : Word} {op : Arm64.Instr}
    (listed : ∀ i : Fin (p.code.length / 4), opAt predicate p.code i.val = true)
    (fetched : p.fetch pc = some op) : predicate op = true := by
  let off := (pc - p.base).toNat
  unfold Arm64.Program.fetch at fetched
  split at fetched
  · contradiction
  · change (p.readWordOff off).bind Arm64.decode = some op at fetched
    obtain ⟨word, found, _⟩ := Option.bind_eq_some_iff.mp fetched
    have room : off % 4 = 0 ∧ off + 4 ≤ p.code.length := by
      unfold Arm64.Program.readWordOff at found
      split at found
      · contradiction
      · rename_i aligned
        split at found
        · rename_i a b c d rest shape
          have size := congrArg List.length shape
          simp only [List.length_drop, List.length_cons] at size
          exact ⟨by simpa only [not_not] using aligned, by omega⟩
        · contradiction
    have pos : 4 * (off / 4) = off := by omega
    have within : off / 4 < p.code.length / 4 := by omega
    have scalar := listed ⟨off / 4, within⟩
    change (((p.readWordOff (4 * (off / 4))).bind Arm64.decode).map predicate).getD false = true at scalar
    rwa [pos, fetched] at scalar

private abbrev scalarAt := opAt isScalar

set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem wrapper_scalar :
    ∀ i : Fin ((program 0).code.length / 4), scalarAt (program 0).code i.val = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem affine_scalar (image : AffineImage) :
    let p := Secp256k1PointAffine.ARM64.images 0 image
    ∀ i : Fin (p.code.length / 4), scalarAt p.code i.val = true := by
  cases image <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem scalar_fetch {base pc : Word} {image : Image} {op : Arm64.Instr}
    (fetched : (images base image).fetch pc = some op) : isScalar op = true := by
  cases image with
  | wrapper =>
    apply from_image (p := program base) _ fetched
    exact wrapper_scalar
  | mul image =>
    simp [isScalar, Secp256k1PointMul.ARM64.scalar_fetch fetched]
  | affine image =>
    apply from_image (p := images base (.affine image)) _ fetched
    have same : (images base (.affine image)).code =
        (Secp256k1PointAffine.ARM64.images 0 image).code := by cases image <;> rfl
    rw [same]
    exact affine_scalar image

inductive ScalarSchedule {base : Word} {scope : BorrowScope}
    (env : BorrowEnvironment scope (fun _ => True)) :
    Nat → State → List InstructionObservation → State → Prop where
  | nil (tick : Nat) (s : State) : ScalarSchedule (base := base) env tick s [] s
  | step {tick : Nat} {s out : State} {op : Arm64.Instr} {image : Image}
      {events : List InstructionObservation}
      (scalar : isScalar op = true)
      (allowed : Operation op)
      (running : (env.advance tick s.cpu).status = .Running)
      (site : (images base image).fetch (env.advance tick s.cpu).pc = some op)
      (fetched : (images base image).fetchMem (env.advance tick s.cpu).mem (env.advance tick s.cpu).pc = some op)
      (global : GlobalTail (execute op (env.advance tick s.cpu)) = GlobalTail (env.advance tick s.cpu))
      (safe : ¬ DataRace (observedAccessEvent (instructionObservation op (env.advance tick s.cpu))) (env.event tick s.cpu))
      (tail : ScalarSchedule (base := base) env (tick + 1) ⟨execute op (env.advance tick s.cpu), s.fpcr⟩ events out) :
      ScalarSchedule (base := base) env tick s (instructionObservation op (env.advance tick s.cpu) :: events) out

set_option maxHeartbeats 6000000 in
theorem lift_scalar_schedule {base : Word} {scope : BorrowScope}
    {env : BorrowEnvironment scope (fun _ => True)} {tick : Nat} {s out : Arm64.State}
    {events : List InstructionObservation} (run : LinkedSchedule (images base) env tick s events out)
    (fpcr : BitVec 32) :
    ScalarSchedule (base := base) env tick ⟨s, fpcr⟩ events ⟨out, fpcr⟩ := by
  induction run with
  | nil tick cpu => exact .nil tick ⟨cpu, fpcr⟩
  | step allowed running site fetched global safe _ ih =>
    exact .step (scalar_fetch site) allowed running site fetched global safe ih

theorem ScalarSchedule.preservesFPCR {base : Word} {scope : BorrowScope}
    {env : BorrowEnvironment scope (fun _ => True)} {tick : Nat} {s t : State}
    {events : List InstructionObservation} (run : ScalarSchedule (base := base) env tick s events t) :
    t.fpcr = s.fpcr := by
  induction run with
  | nil => rfl
  | step _ _ _ _ _ _ _ _ ih => exact ih
structure ScalarRegisters (s t : Arm64.State) : Prop where
  vectors : t.vregs = s.vregs
  fpsr : t.fpsr = s.fpsr
  tls : t.tpidrEl0 = s.tpidrEl0
  x18 : t.readReg64 .x18 = s.readReg64 .x18

theorem ScalarRegisters.after {s t u : Arm64.State} (right : ScalarRegisters t u)
    (left : ScalarRegisters s t) : ScalarRegisters s u :=
  ⟨right.vectors.trans left.vectors, right.fpsr.trans left.fpsr, right.tls.trans left.tls, right.x18.trans left.x18⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem scalar_fields {op : Arm64.Instr} (scalar : isScalar op = true) (s : Arm64.State) :
    (execute op s).vregs = s.vregs ∧ (execute op s).fpsr = s.fpsr ∧
      (execute op s).tpidrEl0 = s.tpidrEl0 := by
  cases op <;> simp only [isScalar, Secp256k1PointMul.ARM64.imageScalar, Secp256k1PointAdd.ARM64.scalarInstruction,
    ordinaryScalar, Bool.false_or, Bool.false_eq_true] at scalar
  case tbz =>
    simp only [execute, Arm64.execInstWithSvc]
    repeat' split
    all_goals exact ⟨rfl, rfl, rfl⟩
  case bl => exact ⟨rfl, rfl, rfl⟩
  case dataProc2 width op dst src ct =>
    cases width <;> cases op <;> simp at scalar
    cases dst <;> exact ⟨rfl, rfl, rfl⟩
  all_goals
    simp only [execute, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.execAddSubExt,
      Arm64.execAddSubCarry, Arm64.execLdr, Arm64.execLdp, Arm64.execStr, Arm64.execStp,
      Arm64.execMoveWide, Arm64.execLogicalImm, Arm64.execDataProc1, Arm64.execDataProc3,
      Arm64.execAddSubShift, Arm64.execLogicalShift, Arm64.execBitfield, Arm64.execCondSelect,
      Arm64.State.writeReg, Arm64.State.writeReg64]
  all_goals repeat' split
  all_goals exact ⟨rfl, rfl, rfl⟩

private def extraX18 (op : Arm64.Instr) : Bool :=
  match op with
  | .bl .. | .tbz .. => true
  | .dataProc2 .W64 .LSRV (.gpr dst) .. => dst != 18#5
  | .dataProc2 .W64 .LSRV _ .. => true
  | _ => false

private def keepsX18 (op : Arm64.Instr) : Bool :=
  Crypto.AES128CTR.ARM64.preservesRegisters (· == 18) op || extraX18 op

set_option maxRecDepth 50000 in
set_option maxHeartbeats 14000000 in
private theorem x18_image (image : Image) :
    ∀ i : Fin ((images 0 image).code.length / 4), opAt keepsX18 (images 0 image).code i.val = true := by
  cases image with
  | wrapper => decide +kernel
  | mul i =>
    cases i with
    | wrapper => decide +kernel
    | add i =>
      cases i with
      | wrapper => decide +kernel
      | child op => cases op <;> decide +kernel
    | double i =>
      cases i with
      | wrapper => decide +kernel
      | child op => cases op <;> decide +kernel
  | affine i => cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem x18_fetch {base pc : Word} {i : Image} {op : Arm64.Instr}
    (fetched : (images base i).fetch pc = some op) : keepsX18 op = true := by
  apply from_image _ fetched
  have bytes : (images base i).code = (images 0 i).code := by
    cases i with
    | wrapper => rfl
    | mul i =>
      cases i with
      | wrapper => rfl
      | add i => cases i <;> rfl
      | double i => cases i <;> rfl
    | affine i => cases i <;> rfl
  rw [bytes]
  exact x18_image i

set_option maxRecDepth 16000 in
set_option maxHeartbeats 7000000 in
set_option linter.unusedSimpArgs false in
private theorem x18_kept {op : Arm64.Instr} (safe : keepsX18 op = true) (s : Arm64.State) :
    (execute op s).readReg64 .x18 = s.readReg64 .x18 := by
  have hs : (Crypto.AES128CTR.ARM64.preservesRegisters (· == 18) op || extraX18 op) = true := safe
  have either : Crypto.AES128CTR.ARM64.preservesRegisters (· == 18) op = true ∨ extraX18 op = true := by
    simpa only [Bool.or_eq_true] using hs
  rcases either with ordinary | special
  · exact (Crypto.AES128CTR.ARM64.instruction_register_frame _ s op ordinary).regs 18 (by decide)
  · cases op <;> simp only [extraX18, Bool.false_eq_true] at special
    case bl =>
      simp [execute, Arm64.execInstWithSvc, Arm64.State.readReg64, Arm64.State.writeReg64,
        Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write]
    case tbz =>
      simp only [execute, Arm64.execInstWithSvc]
      split <;> rfl
    case dataProc2 w k dst src cnt =>
      cases w <;> cases k <;> cases dst <;> simp_all [extraX18, execute, Arm64.execInstWithSvc, Arm64.execDataProc2,
        Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
        Arm64.RegFile.read, Arm64.RegFile.write]
      split
      · rfl
      · simp only [if_neg (Ne.symm special)]

theorem linked_scalar_registers {base : Word} {s t : Arm64.State} {events : List InstructionObservation}
    (run : Crypto.ARM64.Linked.LinkedExecution (images base) s events t) : ScalarRegisters s t := by
  induction run with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | step _ _ site _ _ ih =>
    obtain ⟨v, f, tl⟩ := scalar_fields (scalar_fetch site) _
    exact ih.after ⟨v, f, tl, x18_kept (x18_fetch site) _⟩

end Discv5.Imported.Secp256k1PublicKey.ARM64
