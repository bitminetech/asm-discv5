import ImportedProofs.Secp256k1Sign.StepPacketResumeARM64

namespace Discv5.OnDatagram.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Copy.ARM64 (Completed Entry)
open Discv5.Imported.Secp256k1LiftX.ARM64 (SaveAccess)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Discv5.PacketDecode.ARM64 (stackBuffer)
open Crypto.Baseline (Region)

set_option maxHeartbeats 6200000
set_option maxRecDepth 54000
attribute [local irreducible] runDecoded Memory.read8 Memory.read64 dispatch normalized

variable {l : LinkLayout} {b : Buffers} {i : Input} {s t u : State}
  {xs ys : List Copy.ARM64.Observation}


variable {d : Decoder} {v : State}
  {a : Landing d l s.pc (s.sp-96) b i (toDecoder l u)}
  {env : a.entry.call.Environment} {tick : Nat} {events : List InstructionObservation}

variable {base : BitVec 64} {size : Nat}

variable {P : BitVec 64 → Prop}

theorem StepHost.call {s₀ : Arm64.State} {n : Nat} {params : Parameters}
    (h : StepHost params.link params.decoder params.buffers i s)
    (entered : Step.ARM64.Entered params.link base params.buffers (.datagram i) size s)
    (scope : Crypto.Baseline.BorrowScope) (rights : FrameRights scope s params.buffers)
    (start : s = Step.ARM64.invoke params.link base (.datagram i) s₀)
    (loan : StepLoan (h.ticket entered) (Step.ARM64.unread P s₀ n)) :
    let a := h.invocation (params := params) entered scope rights
    ∃ z rest, Verified a z rest ∧ Step.ARM64.HandlerFrame P base (.datagram i) s₀ z.final n := by
  let a := h.invocation (params := params) entered scope rights
  obtain ⟨z,rest,verified,keep⟩ := a.step loan
  refine ⟨z,rest,verified,?_⟩
  have ret : RecordBuild.ARM64.Returned s z.final := verified.abi
  change ∀ q, Step.ARM64.unread P s₀ n q → z.final.mem.read8 q = s.mem.read8 q at keep
  have entry := entered
  rw [start] at entry ret keep
  exact Step.ARM64.resume_handler entry ret keep

end Discv5.OnDatagram.ARM64
