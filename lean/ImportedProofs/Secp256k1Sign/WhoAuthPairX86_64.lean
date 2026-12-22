import ImportedProofs.Secp256k1Sign.WhoChecksX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read)
open Discv5.Copy.X86_64 (Observation Grants)
open Discv5.SendMessage (Within)
open Discv5.DeriveKeys.X86_64 (Completed)
open Crypto.HMACSHA256.X86_64 (savedBase)

set_option maxRecDepth 38000
set_option maxHeartbeats 3000000
attribute [local irreducible] publicKey ephemeral DeriveKeys.reference IDSign.reference invokeSite

variable {s t u v x y : Cpu} {i k : Input} {j : Nat} {l : LinkLayout} {pt qt : Vector UInt8 33}
  {xs ys : List Observation}
variable {g f : Grants}


open Crypto.Baseline (BorrowScope Authority)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.DeriveKeys.X86_64 (InstructionObservation)

open EthLibIdentity.Networking.Discv5 (SessionKeys)
variable {keys keys' : SessionKeys} {z w : Cpu}


open Discv5.IDSign.X86_64 (Invocation)
open Crypto.X86_64.SHA (stablePlatform)
variable {program : IDSign.X86_64.LinkLayout} {base : Val} {c d : Invocation program base}

theorem AtSign.pair (h : AtSign l s i j pt keys x c.cpu) (h' : AtSign l t k j qt keys' y d.cpu)
    (left : SignAccess c.outer s i c.cpu) (right : SignAccess d.outer t k d.cpu)
    (pc : s.rip = t.rip) (sp : s.regs.rsp = t.regs.rsp) (pub : SigningPublic i k)
    (e : c.Environment) (f : d.Environment) (one two : Nat) :
    ∃ z w trace, c.Scheduled e one trace z ∧ d.Scheduled f two trace w ∧
      stablePlatform z = stablePlatform c.cpu ∧ stablePlatform w = stablePlatform d.cpu ∧
      IDSign.X86_64.Post c.outer c.cpu z ∧ IDSign.X86_64.Post d.outer d.cpu w ∧
      AfterSign s i j pt keys (signedState l z) ∧ AfterSign t k j qt keys' (signedState l w) ∧
      invokeEvents l .sign x = invokeEvents l .sign y ∧
      parentTrace (block l (.test .signed)) z = parentTrace (block l (.test .signed)) w ∧
      (signedState l z).rip = (signedState l w).rip := by
  obtain ⟨z,w,tr,r₁,r₂,t₁,f₁,t₂,f₂⟩ :=
    Sign.pair (c := c) (d := d) (by rw [h.call.back,h'.call.back,pc])
      (c.pc.trans d.pc.symm)
      (by change c.cpu.regs.rsp = d.cpu.regs.rsp; rw [h.call.stack,h'.call.stack,sp])
      h.call.args h'.call.args pub h.before.wait h.before.key h'.before.key
      (by rw [h.derived];rfl) e f one two
  have a₁ := h.advance left t₁
  have a₂ := h'.advance right t₂
  exact ⟨z,w,tr,r₁,r₂,f₁,f₂,t₁,t₂,a₁,a₂,h.events h' pc sp,
    h.call.events h'.call t₁ t₂ pc a₁ a₂ pub⟩

end Discv5.OnWhoareyou.X86_64
