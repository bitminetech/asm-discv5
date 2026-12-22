import ImportedProofs.Secp256k1Sign.StepPacketResumeX86_64

namespace Discv5.OnDatagram.X86_64

open X86
open Discv5.Copy.X86_64 (Grants Completed Entry Observation)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (savedBase frame_saved_outside frame_saved_memory store64_outside)
open Crypto.ChaCha20.X86_64 (execute)

set_option maxHeartbeats 6200000
set_option maxRecDepth 54000
attribute [local irreducible] execute Mem.readSize Mem.writeSize normalized

variable {l : LinkLayout} {b : Buffers} {i : Input} {s t u : Cpu}
  {xs ys : List Observation} {f g : Grants}


open Crypto.Baseline (Authority)
open Crypto.Poly1305.X86_64 (DataGrants)
open Discv5.IDVerify.X86_64.CallerABI (returnPC Returned)
open Discv5.PacketDecode.X86_64 (NativeSchedule NativeEvent)

variable {d : PacketDecode.X86_64.Program} {A : Authority} {v : Cpu}
  {a : Landing d l s.rip (s.regs.rsp-64+8) b i (toDecoder l u)}
  {env : a.entry.call.Environment} {tick : Nat} {events : List NativeEvent}

variable {base : BitVec 64} {size : Nat}

variable {P : BitVec 64 → Prop}

theorem StepHost.call {s₀ : X86.Cpu} {n : Nat} {params : Parameters}
    (h : StepHost A params.link params.decoder params.buffers i f g s)
    (entered : Step.X86_64.Entered params.link base params.buffers (.datagram i) size s)
    (scope : Crypto.Baseline.BorrowScope) (rights : FrameRights scope s params.buffers)
    (start : s = Step.X86_64.invoke params.link base (.datagram i) s₀)
    (off : ∀ q, Step.X86_64.unread P s₀ n q → ∀ k < 8, q ≠ s₀.regs.rsp-8 + BitVec.ofNat 64 k)
    (loan : StepLoan (h.ticket entered) (Step.X86_64.unread P s₀ n)) :
    let a := h.invocation (params := params) entered scope rights
    ∃ z rest, Verified a z rest ∧ Step.X86_64.HandlerFrame P base (.datagram i) s₀ z.final n := by
  let a := h.invocation (params := params) entered scope rights
  obtain ⟨z,rest,verified,keep⟩ := a.step loan
  refine ⟨z,rest,verified,?_⟩
  obtain ⟨body,ret,_⟩ := verified.abi
  change Returned s body z.final at ret
  change ∀ q, Step.X86_64.unread P s₀ n q → z.final.mem.read q = s.mem.read q at keep
  have entry := entered
  rw [start] at entry ret keep
  exact Step.X86_64.resume_handler entry ret off keep

end Discv5.OnDatagram.X86_64
