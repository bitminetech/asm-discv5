import ImportedProofs.Secp256k1PublicKey.X86_64.ScheduledOutcome
import ImportedProofs.Secp256k1PublicKey.X86_64.OutcomeTrace

namespace Discv5.Imported.Secp256k1PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event byteView savedReg)
open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.HMACSHA256.X86_64 (frame_saved_outside savedBase)
open Discv5.Imported.Secp256k1PublicKey.ARM64 (compressedAt)
open Secp256k1PointMul.X86_64 (instructionCount)
open Secp256k1PointAffine.X86_64.Bounds (maxSteps)

structure OutcomeAuthority (base : Val) (a : Authority) (scope : BorrowScope) (s : Cpu) where
  selection : RejectionAdmission base s a
  schedule : ScheduleAuthority base a scope s
  output : ∀ i : Fin 33, scope.protected (outputAddress s i)
  outputAway : ∀ i : Fin 33, 48 ≤ (outputAddress s i - savedBase s).toNat
  success : validScalar (scalarOf s) → SuccessStages base a s (dispatched s) (preparedAt s) (multiplyAt s)

structure ScheduledOutcome (s t : Cpu) (answer : Outcome) : Prop where
  reference : Matches (scalarOf s) answer
  status : t.regs.get .rax = answer.status.toBitVec
  continuation : t.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : t.regs.get .rsp = s.regs.get .rsp + 8#64
  live : t.ms = none
  saved : ∀ i : Fin 6, t.regs.get (savedReg i) = s.regs.get (savedReg i)
  output : compressedAt (byteView t.mem) (s.regs.get .rsi) =
    match answer with
    | .valid bytes => bytes
    | .invalid => compressedAt (byteView s.mem) (s.regs.get .rsi)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem outcome_pair_scheduled {base : Val} {a b : Authority} {s t : Cpu} {scopeS scopeT : BorrowScope}
    (envS : Environment scopeS) (envT : Environment scopeT)
    (h : OutcomeAuthority base a scopeS s) (j : OutcomeAuthority base b scopeT t)
    (same : PublicEntry s t) (declassified : validScalar (scalarOf s) ↔ validScalar (scalarOf t))
    (tickS tickT : Nat) :
    ∃ events outS outT answerS answerT,
      ObservableReturn base a envS tickS s outS events ∧ ObservableReturn base b envT tickT t outT events ∧
      events.length ≤ instructionCount + maxSteps + 100 ∧
      ScheduledOutcome s outS answerS ∧ ScheduledOutcome t outT answerT := by
  by_cases validS : validScalar (scalarOf s)
  · have validT := declassified.mp validS
    have hs := h.success validS
    obtain ⟨left, u, runS, resultS, ⟨traceS⟩⟩ := successful_serial_traced h.selection.initial validS hs
    obtain ⟨right, v, runT, resultT, ⟨traceT⟩⟩ := successful_serial_traced j.selection.initial validT (j.success validT)
    have eq := traceS.public traceT same h.selection.initial.live j.selection.initial.live validS validT
      hs.mulTarget hs.affineTarget
    rw [← eq] at runT
    obtain ⟨m, ls, keptS, platformS, readS, firstS, accessS⟩ := scheduled_return envS h.schedule runS tickS
    obtain ⟨n, rs, keptT, platformT, readT, firstT, accessT⟩ := scheduled_return envT j.schedule runT tickT
    have outputS := compressed_view_agree (fun i => keptS _ (h.output i))
    have outputT := compressed_view_agree (fun i => keptT _ (j.output i))
    exact ⟨left, _, _, .valid (compressedAt (byteView u.mem) (s.regs.get .rsi)),
      .valid (compressedAt (byteView v.mem) (t.regs.get .rsi)),
      ⟨ls, firstS, accessS, platformS, readS⟩, ⟨rs, firstT, accessT, platformT, readT⟩, traceS.bound,
      ⟨resultS.output, resultS.status, resultS.pc, resultS.stack, resultS.live, resultS.saved, outputS⟩,
      ⟨resultT.output, resultT.status, resultT.pc, resultT.stack, resultT.live, resultT.saved, outputT⟩⟩
  · have validT : ¬ validScalar (scalarOf t) := fun ht => validS (declassified.mpr ht)
    obtain ⟨left, u, runS, count, resultS, traceS⟩ := reject_replay_traced h.selection validS
    obtain ⟨right, v, runT, _, resultT, traceT⟩ := reject_replay_traced j.selection validT
    obtain ⟨_, _, ds⟩ := dispatch_replay_traced h.selection.initial
    obtain ⟨_, _, dt⟩ := dispatch_replay_traced j.selection.initial
    have pcS : (dispatched s).rip = base + 0x186#64 := by
      unfold scalarOf at validS
      rw [ds.rip, if_neg validS]
    have pcT : (dispatched t).rip = base + 0x186#64 := by
      unfold scalarOf at validT
      rw [dt.rip, if_neg validT]
    have stack : (dispatched s).regs.get .rsp = (dispatched t).regs.get .rsp := by
      rw [ds.stack, dt.stack, same.stack]
    have front := dispatch_public same h.selection.initial.live j.selection.initial.live
    have leave := leave_public (pcS.trans pcT.symm) stack ds.live dt.live
    have eq : left = right := by rw [traceS, traceT, front, leave]
    rw [← eq] at runT
    obtain ⟨m, ls, keptS, platformS, readS, firstS, accessS⟩ := scheduled_return envS h.schedule runS tickS
    obtain ⟨n, rs, keptT, platformT, readT, firstT, accessT⟩ := scheduled_return envT j.schedule runT tickT
    have outputS : compressedAt (byteView m) (s.regs.get .rsi) = compressedAt (byteView s.mem) (s.regs.get .rsi) := by
      apply compressed_view_agree
      intro i
      change m.read (outputAddress s i) = s.mem.read (outputAddress s i)
      rw [keptS _ (h.output i), resultS.memory]
      exact frame_saved_outside .finish s _ (h.outputAway i)
    have outputT : compressedAt (byteView n) (t.regs.get .rsi) = compressedAt (byteView t.mem) (t.regs.get .rsi) := by
      apply compressed_view_agree
      intro i
      change n.read (outputAddress t i) = t.mem.read (outputAddress t i)
      rw [keptT _ (j.output i), resultT.memory]
      exact frame_saved_outside .finish t _ (j.outputAway i)
    have bound : left.length ≤ instructionCount + maxSteps + 100 := by rw [count]; omega
    exact ⟨left, _, _, .invalid, .invalid,
      ⟨ls, firstS, accessS, platformS, readS⟩, ⟨rs, firstT, accessT, platformT, readT⟩, bound,
      ⟨validS, resultS.status, resultS.rip, resultS.stack, resultS.alive, resultS.saved, outputS⟩,
      ⟨validT, resultT.status, resultT.rip, resultT.stack, resultT.alive, resultT.saved, outputT⟩⟩

end Discv5.Imported.Secp256k1PublicKey.X86_64
