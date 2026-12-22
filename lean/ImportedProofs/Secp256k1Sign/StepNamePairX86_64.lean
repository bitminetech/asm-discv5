import ImportedProofs.Secp256k1Sign.StepNamePublicX86_64

namespace Discv5.Step.X86_64

open X86
open Zero.ARM64 (Within)
open Crypto.X86_64 (byteView byteView_read byteView_read64)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : Cpu}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word} {A : Crypto.Baseline.Authority}

variable {x y v w : Cpu} {tr tr' : List OwnedKey.X86_64.Access}

theorem KeyRun.same {a₁ a₂ : OwnedKey.X86_64.Authority}
    (one : KeyRun l base s t n a₁ tr)
    (two : KeyRun l base x y n a₂ tr')
    (left : NameRequest base v s b p n) (right : NameRequest base w x b p n)
    (a : s.rip = base+406) (d : x.rip = base+406)
    (addr : position v = position w) (stack : s.regs.rsp = x.regs.rsp) :
    tr = tr' ∧ (keyPath t.regs.rax) = (keyPath y.regs.rax) := by
  obtain ⟨sp₁,link₁,key₁,len₁,bytes₁⟩ := one.public_input left a
  obtain ⟨sp₂,link₂,key₂,len₂,bytes₂⟩ := two.public_input right d
  have pub : OwnedKey.X86_64.PublicEq (enter l .ownedKey base s) (enter l .ownedKey base x) := by
    refine ⟨rfl,by rw [sp₁,sp₂,stack],
      by rw [key₁,key₂,addr],link₁.trans link₂.symm,len₁.trans len₂.symm,?_⟩
    intro k hk
    have fit : k < (word b (p+16)).toNat := by
      simp only [OwnedKey.X86_64.input,len₁] at hk
      split at hk <;> omega
    exact (bytes₁ k fit).trans (bytes₂ k fit).symm
  have equal := _root_.X86_64.discv5_owned_key.equal
  have trEq := equal.publicTrace _ _ _ _ _ _ _ _ one.entry two.entry pub one.done two.done
  have valEq := equal.disclosure _ _ _ _ _ _ _ _ one.entry two.entry pub one.done two.done
  exact ⟨trEq,congrArg keyPath valEq⟩

end Discv5.Step.X86_64
