import ImportedProofs.Secp256k1PointMul.ARM64.ImageGeometry

namespace Discv5.Imported.Secp256k1PointMul.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.CallFrame (ordinaryScalar)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.AES128CTR.ARM64 (instruction_register_frame preservesRegisters)

def imageScalar (op : Arm64.Instr) : Bool :=
  Secp256k1PointAdd.ARM64.scalarInstruction op || match op with
  | .dataProc2 .W64 .LSRV .. => true
  | _ => false

private theorem scalar_wrapper :
    ∀ i : Fin 91, ((Crypto.Poly1305.ARM64.decodeAt program (4 * i.val)).map imageScalar).getD false = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem scalar_fetch {base pc : Word} {image : Image} {op : Arm64.Instr}
    (fetched : (images base image).fetch pc = some op) : imageScalar op = true := by
  cases image with
  | add i => simp [imageScalar, Secp256k1PointAdd.ARM64.scalar_fetch fetched]
  | double i => simp [imageScalar, show Secp256k1PointAdd.ARM64.scalarInstruction op = true from
      Secp256k1PointDouble.ARM64.scalar_fetch fetched]
  | wrapper =>
    let prog := images base .wrapper
    let off := (pc - prog.base).toNat
    unfold Arm64.Program.fetch at fetched
    split at fetched
    · contradiction
    · change (prog.readWordOff off).bind Arm64.decode = some op at fetched
      obtain ⟨word, found, _⟩ := Option.bind_eq_some_iff.mp fetched
      have room : off % 4 = 0 ∧ off + 4 ≤ prog.code.length := by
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
      have length : prog.code.length = 364 := image_bytes base .wrapper
      have pos : 4 * (off / 4) = off := by omega
      have within : off / 4 < 91 := by omega
      have scalar := scalar_wrapper ⟨off / 4, within⟩
      change ((Crypto.Poly1305.ARM64.decodeAt program (4 * (off / 4))).map imageScalar).getD false = true at scalar
      rw [pos] at scalar
      change (((prog.readWordOff off).bind Arm64.decode).map imageScalar).getD false = true at scalar
      rwa [fetched] at scalar

structure ScalarPlatform (s t : Arm64.State) : Prop where
  vectors : t.vregs = s.vregs
  fpsr : t.fpsr = s.fpsr
  tls : t.tpidrEl0 = s.tpidrEl0
  globals : GlobalTail t = GlobalTail s

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem scalar_fields {op : Arm64.Instr} (scalar : imageScalar op = true) (s : Arm64.State) :
    (execute op s).vregs = s.vregs ∧ (execute op s).fpsr = s.fpsr ∧
      (execute op s).tpidrEl0 = s.tpidrEl0 := by
  cases op <;> simp only [imageScalar, Secp256k1PointAdd.ARM64.scalarInstruction,
    ordinaryScalar, Bool.false_or, Bool.false_eq_true] at scalar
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

private theorem operation_globals {op : Arm64.Instr} (form : Crypto.ARM64.Linked.Operation op)
    (s : Arm64.State) : GlobalTail (execute op s) = GlobalTail s := by
  cases form with
  | call => rfl
  | pure effect => exact effect.keepsPlatform _
  | localStep allowed =>
    rcases Crypto.Poly1305.ARM64.local_cases allowed with ordinary | extra
    · exact permitted_global_tail _ ordinary _
    · cases op <;> simp only [Crypto.Poly1305.ARM64.extraScalar, Bool.false_eq_true] at extra
      all_goals simp only [execute, Arm64.execInstWithSvc, Arm64.execAddSubCarry,
        Arm64.execDataProc3, Arm64.execCondSelect]
      all_goals repeat' split
      all_goals rfl

theorem linked_platform {base : Word} {s t : Arm64.State} {events : List InstructionObservation}
    (run : LinkedExecution (images base) s events t) : ScalarPlatform s t := by
  induction run with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | step form _ site _ _ later =>
    obtain ⟨v, f, tl⟩ := scalar_fields (scalar_fetch site) _
    exact ⟨later.vectors.trans v, later.fpsr.trans f, later.tls.trans tl,
      later.globals.trans (operation_globals form _)⟩

end Discv5.Imported.Secp256k1PointMul.ARM64
