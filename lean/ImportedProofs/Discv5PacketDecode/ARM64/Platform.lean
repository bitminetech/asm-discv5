import ImportedProofs.Discv5PacketDecode.ARM64.Completion
import Proofs.AES128CTR.ARM64PlatformFrame

namespace Discv5.PacketDecode.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.AES128CTR.ARM64 (checkPlatformImage ctr_platform_image fetched_platform_frame RegisterFrame platformReserved)
open Crypto.ChaCha20.ARM64 (execute)


set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

private def keepsPlatform (op : Instr) : Bool :=
  match op with
  | .bl _ => true
  | _ => Crypto.AES128CTR.ARM64.preservesRegisters platformReserved op

private theorem imageCheck_words (base : Addr) (ws : List (BitVec 32)) :
    checkPlatformImage (Program.ofWords base ws [] noSyscalls) =
      ws.all (fun w => (Arm64.decode w).all keepsPlatform) := by
  induction ws with
  | nil => rfl
  | cons word tail ih =>
    change ((Arm64.decode _).all keepsPlatform &&
      checkPlatformImage (Program.ofWords base tail [] noSyscalls)) = _
    rw [unpack_word, ih]
    rfl

private theorem wrapper_checked {base copy ctr loadBE : Addr} {calls : CallWords}
    (matched : Relocations base copy ctr loadBE calls) :
    checkPlatformImage (program base calls) = true := by
  unfold program
  rw [imageCheck_words]
  unfold words
  simp only [List.all_cons, List.all_nil, matched.copyMasked, matched.ctr, matched.copyNonce,
    matched.copyIv, matched.copyAssociated, matched.copyMessageId, matched.copyIdNonce,
    matched.loadSequence, matched.copyHandshakeId, matched.copySignature, matched.copyKey,
    matched.copyRecord, Option.all_some, keepsPlatform]
  decide +kernel

private theorem code_checked {base copy ctr loadBE : Addr} {calls : CallWords}
    (matched : Relocations base copy ctr loadBE calls) (r : Routine) :
    checkPlatformImage (imageAt base copy ctr loadBE calls r) = true := by
  cases r with
  | decode => exact wrapper_checked matched
  | copy => change checkPlatformImage (Discv5.Copy.ARM64.program 0#64) = true; decide +kernel
  | loadBE => change checkPlatformImage (Discv5.LoadBE.ARM64.program 0#64) = true; decide +kernel
  | ctr child => exact ctr_platform_image child ctr

theorem execution_platform {base copy ctr loadBE : Addr} {calls : CallWords}
    {s t : State} {events : List InstructionObservation}
    (matched : Relocations base copy ctr loadBE calls)
    (run : LinkedExecution (imageAt base copy ctr loadBE calls) s events t) :
    RegisterFrame platformReserved s t := by
  induction run with
  | nil => exact RegisterFrame.refl _ _
  | step _ _ signed _ _ ih => exact (fetched_platform_frame (code_checked matched _) signed).trans ih

theorem schedule_platform {base copy ctr loadBE : Addr} {calls : CallWords}
    {s t : State} {events : List InstructionObservation} {loan : Crypto.Baseline.BorrowScope}
    {env : BorrowEnvironment loan (fun _ => True)} {tick : Nat}
    (matched : Relocations base copy ctr loadBE calls)
    (run : LinkedSchedule (imageAt base copy ctr loadBE calls) env tick s events t) :
    RegisterFrame platformReserved s t := by
  induction run with
  | nil => exact RegisterFrame.refl _ _
  | @step tick s out op routine rest allowed running signed fetched globals safe tail ih =>
    have frame := fetched_platform_frame (code_checked matched routine) signed
    have before : RegisterFrame platformReserved s (env.advance tick s) :=
      (RegisterFrame.refl _ _).of_projection (env.cpu tick s).symm
    exact before.trans (frame.trans ih)

end Discv5.PacketDecode.ARM64
