import ImportedProofs.Secp256k1Sign.WhoAtSignARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64
open Discv5.Copy.ARM64 (Observation)
open Discv5.SendMessage (Within)
open Discv5.DeriveKeys.ARM64 (Completed)
open Crypto.ARM64.Imported

set_option maxRecDepth 38000
set_option maxHeartbeats 3000000
attribute [local irreducible] publicKey ephemeral DeriveKeys.reference IDSign.reference invokeSite

variable {s t u v x y : State} {i k : Input} {j : Nat} {l : LinkLayout} {pt qt : Vector UInt8 33}
  {xs ys : List Observation}




open Discv5.SendMessage (offset_within)
open Crypto.Baseline (BorrowScope)


open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Discv5.SendMessage (Changes)
variable {keys : SessionKeys}


variable {program : IDSign.ARM64.LinkLayout} {scope : BorrowScope}
def signedState (l : LinkLayout) (v : State) := runDecoded (block l (.test .signed)) v

structure SignAccess (scope : BorrowScope) (s : State) (i : Input) (u : State) : Prop where
  text : ∀ b < extent, scope.protected (s.pc + BitVec.ofNat 64 b)
  stack : Within (IDSign.ARM64.stack u) i.layout.stack
  seen : ∀ q, held i q → scope.protected q
  queue : ∀ q, i.layout.actions.Contains q → scope.protected q
  saved : ∀ b < 96, scope.protected (s.sp - 96 + BitVec.ofNat 64 b)

theorem AtSign.advance {rc} (h : AtSign l s i j pt keys t u)
    (a : SignAccess scope s i u)
    (run : IDSign.ARM64.Returned u v rc)
    (frame : ∀ q, scope.protected q → ¬(IDSign.ARM64.callScope program u).exclusive q →
      v.mem.cells q = u.mem.cells q) :
    AfterSign s i j pt keys (signedState l v) := by
  have kept := h.kept.sign h.call frame a.stack a.queue a.saved
  obtain ⟨active,header,signed,effect,test⟩ :=
    h.call.leave run kept.valid a.stack a.seen frame
  obtain ⟨used,cert⟩ := h.result signed effect
  rw [signedState,test]
  exact ⟨h.before.key,h.before.wait,h.derived,⟨kept.valid,kept.free,kept.queue,kept.saved⟩,
    ⟨⟨active.stack,active.live,active.slot,active.state,active.challenge,active.work⟩,header⟩,
    rfl,used,cert⟩

end Discv5.OnWhoareyou.ARM64
