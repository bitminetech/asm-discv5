import ImportedProofs.Secp256k1Sign.StepNamePublicARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Zero.ARM64 (Within)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : State}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.HMACSHA256.ARM64 (decodedEvents)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}

variable {x y v w : State} {tr tr' : List OwnedKey.ARM64.Access}

theorem KeyRun.same
    (one : KeyRun l base s t n tr)
    (two : KeyRun l base x y n tr')
    (left : NameRequest base v s b p n) (right : NameRequest base w x b p n)
    (a : s.pc = base+380) (d : x.pc = base+380)
    (addr : position v = position w) (stack : s.sp = x.sp) :
    tr = tr' ∧ (keyPath (t.readReg64 .x0)) = (keyPath (y.readReg64 .x0)) := by
  obtain ⟨sp₁,link₁,key₁,len₁,bytes₁⟩ := one.public_input left a
  obtain ⟨sp₂,link₂,key₂,len₂,bytes₂⟩ := two.public_input right d
  have pub : OwnedKey.ARM64.PublicEq (keyEntry l base s) (keyEntry l base x) := by
    refine ⟨rfl,by rw [sp₁,sp₂,stack],
      by rw [key₁,key₂,addr],len₁.trans len₂.symm,link₁.trans link₂.symm,?_⟩
    intro k hk
    have fit : k < (word b (p+16)).toNat := by
      simp only [OwnedKey.ARM64.input,len₁] at hk
      split at hk <;> omega
    exact (bytes₁ k fit).trans (bytes₂ k fit).symm
  have equal := _root_.ARM64.discv5_owned_key.equal
  have trEq := equal.publicTrace _ _ _ _ _ _ one.entry two.entry pub one.done two.done
  have valEq := equal.disclosure _ _ _ _ _ _ one.entry two.entry pub one.done two.done
  exact ⟨trEq,congrArg keyPath valEq⟩

end Discv5.Step.ARM64
