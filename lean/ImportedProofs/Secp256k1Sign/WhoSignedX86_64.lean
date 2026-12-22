import ImportedProofs.Secp256k1Sign.WhoAtSignX86_64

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



open Discv5.SendMessage (offset_within)
open Crypto.Baseline (BorrowScope)


open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Discv5.SendMessage (Changes)
variable {keys : SessionKeys}


open Crypto.ChaCha20.X86_64 (execute)
variable {scope : BorrowScope}
def signedState (l : LinkLayout) (v : Cpu) := execute (block l (.test .signed)) v

structure SignAccess (scope : BorrowScope) (s : Cpu) (i : Input) (u : Cpu) : Prop where
  text : ∀ b < extent, scope.protected (s.rip + BitVec.ofNat 64 b)
  stack : Within (IDSign.X86_64.stack u) i.layout.stack
  seen : ∀ q, held i q → scope.protected q
  queue : ∀ q, i.layout.actions.Contains q → scope.protected q
  saved : ∀ b < 56, scope.protected (savedBase s + BitVec.ofNat 64 b)
  exit : canonical (s.rip + 593) = true

theorem AtSign.advance (h : AtSign l s i j pt keys t u)
    (a : SignAccess scope s i u)
    (run : IDSign.X86_64.Post scope u v) :
    AfterSign s i j pt keys (signedState l v) := by
  have kept := h.kept.sign h.call run a.stack a.queue a.saved
  obtain ⟨active,header,signed,effect,ip,live,regs,mem,_⟩ :=
    h.call.leave run kept.valid a.stack a.seen a.exit
  obtain ⟨used,cert⟩ := h.result signed effect
  unfold signedState
  refine ⟨h.before.key,h.before.wait,h.derived,⟨kept.valid,kept.free,kept.actions,?_,?_⟩,
    ⟨⟨?_,live,?_,?_,?_,?_⟩,?_⟩,ip,?_,?_⟩
  · rw [mem]; exact kept.queue
  · intro b hb
    rw [mem]; exact kept.saved b hb
  · rw [regs]; exact active.stack
  · rw [regs]; exact active.slot
  · rw [regs]; exact active.state
  · rw [regs]; exact active.challenge
  · rw [regs]; exact active.work
  · rw [regs]; exact header
  · rw [mem]; exact used
  · rw [mem]; exact cert

end Discv5.OnWhoareyou.X86_64
