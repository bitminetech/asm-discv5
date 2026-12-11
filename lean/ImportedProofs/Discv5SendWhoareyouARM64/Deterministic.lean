import ImportedProofs.Discv5SendWhoareyouARM64.Pipeline

namespace Discv5.SendWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.AES128CTR.ARM64 (CtrNativeRun CtrRoutine)

private theorem fragment_unique {image : Program} {s t u : State} {code : List Instr}
    {a b : List InstructionObservation} (first : Replay image s code a t)
    (second : Replay image s code b u) : t = u ∧ a = b := by
  induction first generalizing u b with
  | nil => cases second; exact ⟨rfl, rfl⟩
  | step _ _ _ _ ih =>
    cases second with
    | step _ _ _ later =>
      obtain ⟨rfl, rfl⟩ := ih later
      exact ⟨rfl, rfl⟩

theorem ctr_unique {base exit : Address} {s t u : State}
    {a b : List InstructionObservation} (first : CtrNativeRun base s a t)
    (second : CtrNativeRun base s b u) (firstExit : t.pc = exit) (secondExit : u.pc = exit)
    (outside : ∀ r : CtrRoutine, (r.program base).fetch exit = none) :
    t = u ∧ a = b := by
  induction first generalizing u b with
  | nil =>
    cases second with
    | nil => exact ⟨rfl, rfl⟩
    | @step _ _ _ r _ _ _ declared _ _ =>
      rw [firstExit, outside r] at declared
      contradiction
  | @step _ _ _ r _ _ _ declared fetched _ ih =>
    cases second with
    | nil =>
      rw [secondExit, outside r] at declared
      contradiction
    | step _ _ _ fetched' tail =>
      have eq := fetched_instruction fetched fetched'
      cases eq
      obtain ⟨rfl, rfl⟩ := ih tail firstExit secondExit
      exact ⟨rfl, rfl⟩

private theorem copy_unique {s t u : State} {a b : List Discv5.Copy.ARM64.Observation}
    (entry : Discv5.Copy.ARM64.Entry s) (left : Discv5.Copy.ARM64.Completed s t a)
    (right : Discv5.Copy.ARM64.Completed s u b) : t = u ∧ a = b := by
  obtain ⟨_, _, _, _, _, _, deterministic, _⟩ := _root_.ARM64.discv5_copy.equal.termination s entry
  have first := deterministic _ _ left
  have second := deterministic _ _ right
  exact ⟨first.1.trans second.1.symm, first.2.trans second.2.symm⟩

private theorem send_unique {s t u : State} {actual : Nat} {a b : Discv5.SendPacket.ARM64.Transcript}
    (entry : Discv5.SendPacket.ARM64.Entry actual s) (left : Discv5.SendPacket.ARM64.Completed s t a)
    (right : Discv5.SendPacket.ARM64.Completed s u b) : t = u ∧ a = b := by
  obtain ⟨_, _, _, _, deterministic⟩ := _root_.ARM64.discv5_send_packet.equal.termination actual s entry
  have first := deterministic _ _ left
  have second := deterministic _ _ right
  exact ⟨first.1.trans second.1.symm, first.2.trans second.2.symm⟩

theorem execution_unique {s t u : State} {copy ctr send : Address} {calls : CallWords}
    {a b : Transcript} {first second : Boundaries} {actual : Nat} (admitted : CallsAdmitted s copy send actual first)
    (left : Executes s t copy ctr send calls a first) (right : Executes s u copy ctr send calls b second)
    (outside : ∀ r : CtrRoutine, (r.program ctr).fetch (s.pc + 128#64) = none) :
    t = u ∧ a = b ∧ first = second := by
  cases first with
  | mk h m i p q =>
    cases second with
    | mk h' m' i' p' q' =>
      have header := copy_unique admitted.header left.headerCopy right.headerCopy
      have eh : h = h' := header.1
      subst h'
      have aes := ctr_unique left.aes right.aes left.aesReturn right.aesReturn outside
      have em : m = m' := aes.1
      subst m'
      have iv := copy_unique admitted.iv left.ivCopy right.ivCopy
      have ei : i = i' := iv.1
      subst i'
      have packet := copy_unique admitted.packet left.packetCopy right.packetCopy
      have ep : p = p' := packet.1
      subst p'
      have send := send_unique admitted.queue left.send right.send
      have eq : q = q' := send.1
      subst q'
      have ending := fragment_unique left.returnStep right.returnStep
      refine ⟨ending.1, ?_, rfl⟩
      cases a
      cases b
      congr 1
      · exact (fragment_unique left.headerSetup right.headerSetup).2
      · exact (fragment_unique left.headerBL right.headerBL).2
      · exact header.2
      · exact (fragment_unique left.maskSetup right.maskSetup).2
      · exact (fragment_unique left.maskBL right.maskBL).2
      · exact aes.2
      · exact (fragment_unique left.ivSetup right.ivSetup).2
      · exact (fragment_unique left.ivBL right.ivBL).2
      · exact iv.2
      · exact (fragment_unique left.packetSetup right.packetSetup).2
      · exact (fragment_unique left.packetBL right.packetBL).2
      · exact packet.2
      · exact (fragment_unique left.sendSetup right.sendSetup).2
      · exact (fragment_unique left.sendBL right.sendBL).2
      · exact send.2
      · exact (fragment_unique left.restore right.restore).2
      · exact ending.2

theorem serial_correct {s t : State} {copy ctr send : Address} {calls : CallWords}
    {challenge : Challenge} {actual : Nat} {trace : Transcript}
    (entry : Entry s copy ctr send calls challenge actual) (ran : Serial s t copy ctr send calls trace) :
    Result s t challenge ∧ SavedABI s t := by
  obtain ⟨mid, native⟩ := ran
  obtain ⟨canonical, events, boundary, checked, admitted, result, abi, _, _⟩ := serial_execution entry
  obtain ⟨rfl, _, _⟩ := execution_unique admitted checked native entry.prep.maskResumeOutside
  exact ⟨result, abi⟩

end Discv5.SendWhoareyou.ARM64
