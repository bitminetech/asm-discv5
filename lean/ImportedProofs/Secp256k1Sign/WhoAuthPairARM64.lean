import ImportedProofs.Secp256k1Sign.WhoChecksARM64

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



open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open EthLibIdentity.Networking.Discv5 (SessionKeys)
variable {keys keys' : SessionKeys} {z w : State}


open Crypto.Baseline (Authority)
open Discv5.IDSign.ARM64 (Separation)
open Discv5.IDSign.ARM64.Embedded (Host Run)

variable {program : IDSign.ARM64.LinkLayout} {p q : BorrowScope} {a b : Authority}

structure SignGrant (program : IDSign.ARM64.LinkLayout) (a : Authority) (p : BorrowScope)
    (s : State) (i : Input) (u : State) : Prop where
  host : Host program u a p
  separated : Separation program u
  access : SignAccess p s i u

theorem AtSign.pair (h : AtSign l s i j pt keys x u) (h' : AtSign l t k j qt keys' y v)
    (left : SignGrant program a p s i u) (right : SignGrant program b q t k v)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (pub : SigningPublic i k)
    (e : BorrowEnvironment p (fun _ => True)) (f : BorrowEnvironment q (fun _ => True))
    (first second : BitVec 32) (one two : Nat) :
    ∃ before middle after x₁ x₂ y₁ y₂ z w,
      Run program u a e one before middle after x₁ y₁ z ∧
      Run program v b f two before middle after x₂ y₂ w ∧
      IDSign.ARM64.Returned u z (y₁.readReg64 .x0) ∧ IDSign.ARM64.Returned v w (y₂.readReg64 .x0) ∧
      (∀ addr, p.protected addr → ¬(IDSign.ARM64.callScope program u).exclusive addr →
        z.mem.cells addr = u.mem.cells addr) ∧
      (∀ addr, q.protected addr → ¬(IDSign.ARM64.callScope program v).exclusive addr →
        w.mem.cells addr = v.mem.cells addr) ∧
      AfterSign s i j pt keys (signedState l z) ∧ AfterSign t k j qt keys' (signedState l w) ∧
      invokeEvents l .sign x = invokeEvents l .sign y ∧
      decodedEvents (block l (.test .signed)) z = decodedEvents (block l (.test .signed)) w ∧
      (signedState l z).pc = (signedState l w).pc := by
  have c := h.call
  have d := h'.call
  obtain ⟨before,middle,after,x₁,x₂,y₁,y₂,z,w,r₁,r₂,t₁,t₂,f₁,f₂,_⟩ :=
    Sign.embedded left.host right.host left.separated right.separated first second
      (by rw [c.back,d.back,pc]) (by rw [c.pc,d.pc,pc]) (by rw [c.stack,d.stack,sp])
      c.args d.args pub h.before.wait h.before.key h'.before.key (by rw [h.derived];rfl)
      e f one two
  have a₁ := h.advance left.access t₁ f₁
  have a₂ := h'.advance right.access t₂ f₂
  exact ⟨before,middle,after,x₁,x₂,y₁,y₂,z,w,r₁,r₂,t₁,t₂,f₁,f₂,a₁,a₂,h.events h' pc sp,
    c.events d t₁ t₂ pc sp a₁ a₂ pub⟩

end Discv5.OnWhoareyou.ARM64
