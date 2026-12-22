import ImportedProofs.Secp256k1Sign.WhoSavedARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Secp256k1.PublicKey.ARM64 (frame)
open Discv5.SendMessage (Within)
open Discv5.Init.ARM64.KeyCall (Return budget)
open Discv5.Random.ARM64 (BranchWords callerStackRegion)

set_option maxHeartbeats 3000000
set_option maxRecDepth 42000
attribute [local irreducible] keyContext publicKey ephemeral invokeSite

variable {s t u v x y : State} {l : LinkLayout} {i k : Input} {j : Nat}
  {sha copy : BitVec 64} {calls : BranchWords} {tr xs : List InstructionObservation}



variable {ts : List RequestFind.ARM64.Access}


open Crypto.HMACSHA256.ARM64 (decodedEvents frameReturnEvents)
open Discv5.RecordBuild.ARM64 (Returned RestoreGrant)
open Discv5.RecordChange.ARM64 (finish_frame leave_events frame_slots)

def testedKey (l : LinkLayout) (y : State) := runDecoded (block l (.test .key)) y

def badResult (l : LinkLayout) (y : State) := runDecoded (block l .exit) (testedKey l y)

def badEvents (l : LinkLayout) (i : Input) (s t x y : State) :=
  keyEvents l i s t x y ++ [decodedEvents (block l .exit) (testedKey l y)]

structure Invalid (l : LinkLayout) (s : State) (i : Input) (y : State) : Prop where
  position : (testedKey l y).pc = s.pc + 556
  branch : route i = .badKey
  correct : ∀ code, Correct i code (badResult l y).mem
  abi : Returned s (badResult l y)
  trace : decodedEvents (block l .exit) (testedKey l y) =
    frameReturnEvents (s.pc + 556) (s.sp - 96) 96 (s.readReg64 .lr)

theorem Checked.invalid (h : Checked l s i j sha copy calls t x y ts xs tr)
    (o : AnswerEntry l s i j sha copy calls) (ret : RestoreGrant s)
    (bad : publicKey (ephemeral i) = none) : Invalid l s i y := by
  obtain ⟨test,active,selected⟩ := h.sampled.2.2.2
  have step : testedKey l y = y.setPC (s.pc + 556) := by
    rw [testedKey,test,bad];rfl
  have top : (testedKey l y).sp = s.sp - 96 := by rw [step]; exact active.stack
  have live : (testedKey l y).status = .Running := by rw [step]; exact active.live
  have kept : SavedCells s (testedKey l y) := by rw [step]; exact h.cells o
  obtain ⟨saved,restore⟩ := kept.restore top ret
  obtain ⟨abi,mem⟩ := finish_frame saved top live
    (by simpa [State.spAligned] using restore.1) restore.2
  have ip : (testedKey l y).pc = s.pc + 556 := by rw [step];rfl
  obtain ⟨route,ref⟩ := route_key o.wait bad
  refine ⟨ip,route,?_,abi,?_⟩
  · intro code
    rw [badResult,exit_decoded,mem,step]
    exact selected.1.correct (j := ⟨j,waiting_bound o.wait⟩) o.opening.valid o.wait h.actions ref
  · have link : (testedKey l y).mem.read64 ((testedKey l y).sp + 8) = s.readReg64 .lr :=
      frame_slots saved top 1
    rw [exit_decoded,leave_events _ restore.1 restore.2,link,ip,top]

end Discv5.OnWhoareyou.ARM64
