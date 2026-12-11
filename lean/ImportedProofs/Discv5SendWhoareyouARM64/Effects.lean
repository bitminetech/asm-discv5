import ImportedProofs.Discv5SendWhoareyouARM64.Deterministic
import ImportedProofs.Discv5SendWhoareyouARM64.CopySchedule
import Proofs.AES128CTR.ARM64PlatformFrame

namespace Discv5.SendWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.AES128CTR.ARM64
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64
open Crypto.HMACSHA256.ARM64 (fetch_same_cells)

set_option maxRecDepth 8192

def PreservesEffects (s t : State) : Prop :=
  (∀ p, t.mem.perm p = s.mem.perm p) ∧ t.tpidrEl0 = s.tpidrEl0 ∧ t.symtab = s.symtab

theorem PreservesEffects.trans {s t u : State} (first : PreservesEffects s t)
    (second : PreservesEffects t u) : PreservesEffects s u :=
  ⟨fun p => (second.1 p).trans (first.1 p), second.2.1.trans first.2.1, second.2.2.trans first.2.2⟩

private theorem step_globals {op : Instr} (s : State) (admitted : LinkedOperation op)
    (live : (execute op s).status = .Running) : (execute op s).symtab = s.symtab := by
  have same := operation_interleaves admitted (fun _ => True) s s rfl (fun _ _ => rfl)
    (fun _ _ _ _ => trivial) live
  have eq := congrArg State.symtab same.2.2
  exact eq

private theorem fragment_platform (fragment : Fragment) :
    fragment.operations.all (preservesRegisters platformReserved) = true := by
  cases fragment <;> decide +kernel

private theorem fragment_local (fragment : Fragment) : fragment.operations.all localInstruction = true := by
  cases fragment <;> decide +kernel

private theorem replay_effects {image : Program} {s t : State} {code : List Instr}
    {events : List InstructionObservation} (ran : Replay image s code events t)
    (localOps : code.all localInstruction = true)
    (scalar : code.all (preservesRegisters platformReserved) = true) :
    PreservesEffects s t ∧ RegisterFrame platformReserved s t := by
  induction ran with
  | nil s _ => exact ⟨⟨fun _ => rfl, rfl, rfl⟩, RegisterFrame.refl _ _⟩
  | @step s t head tail events _ _ _ rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at localOps scalar
    have regs := instruction_register_frame platformReserved s head scalar.1
    have effect : PreservesEffects s (execute head s) := ⟨local_permissions head localOps.1 s, regs.threadPointer,
      step_globals s (.localStep localOps.1) rest.running⟩
    obtain ⟨later, frame⟩ := ih localOps.2 scalar.2
    exact ⟨PreservesEffects.trans effect later, regs.trans frame⟩

private theorem fragment_effects {image : Program} {s t : State} {events : List InstructionObservation}
    {fragment : Fragment} (ran : Replay image s fragment.operations events t) : PreservesEffects s t :=
  (replay_effects ran (fragment_local fragment) (fragment_platform fragment)).1

private theorem branch_effects {image : Program} {s t : State} {events : List InstructionObservation}
    {off : Address} (ran : Replay image s [.bl off] events t) : PreservesEffects s t := by
  cases ran with
  | step _ _ _ tail =>
    cases tail
    exact ⟨fun _ => rfl, rfl, rfl⟩

private theorem ctr_effects {base : Address} {s t : State} {events : List InstructionObservation}
    (ran : CtrNativeRun base s events t) : PreservesEffects s t := by
  have global : t.symtab = s.symtab := by
    induction ran with
    | nil => rfl
    | @step s t op routine events allowed _ _ _ rest ih =>
      exact ih.trans (step_globals s allowed rest.first_running)
  exact ⟨ran.keeps_permissions, ran.keeps_platform.threadPointer, global⟩

private theorem copy_effects {s t : State} {events : List Discv5.Copy.ARM64.Observation}
    (entry : Discv5.Copy.ARM64.Entry s) (ran : Discv5.Copy.ARM64.Completed s t events) : PreservesEffects s t := by
  have checked := _root_.ARM64.discv5_copy.equal
  have kept := (checked.effects s t events entry ran).1
  have pid := congrArg State.tpidrEl0 kept
  have symbols := congrArg State.symtab kept
  exact ⟨(checked.memorySafety s t events entry ran).2.2, pid, symbols⟩

private theorem queue_effects {s t : State} {actual : Nat} {trace : Discv5.SendPacket.ARM64.Transcript}
    (entry : Discv5.SendPacket.ARM64.Entry actual s)
    (ran : Discv5.SendPacket.ARM64.Completed s t trace) : PreservesEffects s t := by
  have checked := _root_.ARM64.discv5_send_packet.equal
  exact ⟨(checked.memorySafety actual s t trace entry ran).2.2.2.2.2, checked.effects actual s t trace entry ran⟩

theorem execution_effects {s t : State} {copy ctr send : Address} {calls : CallWords} {trace : Transcript}
    {actual : Nat} {mid : Boundaries} (ran : Executes s t copy ctr send calls trace mid)
    (admitted : CallsAdmitted s copy send actual mid) : PreservesEffects s t := by
  have first := (fragment_effects ran.headerSetup).trans
    ((branch_effects ran.headerBL).trans (copy_effects admitted.header ran.headerCopy))
  have mask := (fragment_effects ran.maskSetup).trans
    ((branch_effects ran.maskBL).trans (ctr_effects ran.aes))
  have iv := (fragment_effects ran.ivSetup).trans
    ((branch_effects ran.ivBL).trans (copy_effects admitted.iv ran.ivCopy))
  have last := (fragment_effects ran.packetSetup).trans
    ((branch_effects ran.packetBL).trans (copy_effects admitted.packet ran.packetCopy))
  have send := (fragment_effects ran.sendSetup).trans
    ((branch_effects ran.sendBL).trans (queue_effects admitted.queue ran.send))
  have ret := (replay_effects ran.returnStep (by decide +kernel) (by decide +kernel)).1
  exact first.trans (mask.trans (iv.trans (last.trans (send.trans ((fragment_effects ran.restore).trans ret)))))

theorem serial_effects {s t : State} {copy ctr send : Address} {calls : CallWords} {challenge : Challenge}
    {actual : Nat} {trace : Transcript} (entry : Entry s copy ctr send calls challenge actual)
    (ran : Serial s t copy ctr send calls trace) : PreservesEffects s t := by
  obtain ⟨mid, native⟩ := ran
  obtain ⟨canonical, events, boundary, checked, admitted, _, _⟩ := serial_execution entry
  obtain ⟨rfl, _, _⟩ := execution_unique admitted checked native entry.prep.maskResumeOutside
  exact execution_effects checked admitted

theorem execution_platform {s t : State} {copy ctr send : Address} {calls : CallWords} {trace : Transcript}
    {actual : Nat} {mid : Boundaries} (ran : Executes s t copy ctr send calls trace mid)
    (admitted : CallsAdmitted s copy send actual mid)
    (queue : RegisterFrame platformReserved (mid.queue send) (mid.queued)) :
    RegisterFrame platformReserved s t := by
  have fragment {a b : State} {img : Program} {events : List InstructionObservation}
      {part : Fragment} (step : Replay img a part.operations events b) :
      RegisterFrame platformReserved a b :=
    (replay_effects step (fragment_local part) (fragment_platform part)).2
  have branch {a b : State} {img : Program} {events : List InstructionObservation}
      {off : Address} (step : Replay img a [.bl off] events b) :
      RegisterFrame platformReserved a b := by
    cases step with
    | step _ _ _ tail =>
      cases tail
      exact opcode_platform a rfl
  have first := (fragment ran.headerSetup).trans
    ((branch ran.headerBL).trans (copy_platform admitted.header ran.headerCopy))
  have mask := (fragment ran.maskSetup).trans ((branch ran.maskBL).trans ran.aes.keeps_platform)
  have iv := (fragment ran.ivSetup).trans ((branch ran.ivBL).trans (copy_platform admitted.iv ran.ivCopy))
  have last := (fragment ran.packetSetup).trans
    ((branch ran.packetBL).trans (copy_platform admitted.packet ran.packetCopy))
  have send := (fragment ran.sendSetup).trans ((branch ran.sendBL).trans queue)
  have ret := (replay_effects ran.returnStep (by decide +kernel) (by decide +kernel)).2
  exact first.trans (mask.trans (iv.trans (last.trans (send.trans ((fragment ran.restore).trans ret)))))

end Discv5.SendWhoareyou.ARM64
