import ImportedProofs.Secp256k1Sign.StepNamePublicRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Zero.ARM64 (Within)
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : CPU}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Discv5.LogDistance.RISCV64 (Site)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}

variable {x y v w : CPU} {tr tr' : List OwnedKey.RISCV64.Access}

theorem KeyRun.same {p₁ p₂ : Bucket.RISCV64.Placement}
    {l₁ l₂ : Reseed.RISCV64.TranslatedMemory} {m₁ m₂ o₁ o₂ : RegisterMachine}
    (one : KeyRun l base s t n p₁ l₁ m₁ o₁ tr)
    (two : KeyRun l base x y n p₂ l₂ m₂ o₂ tr')
    (left : NameRequest base v s b p n) (right : NameRequest base w x b p n)
    (a : s.pc = base+300) (d : x.pc = base+300)
    (addr : v.reg 22 = w.reg 22) (stack : s.reg 2 = x.reg 2) :
    tr = tr' ∧ (keyPath (t.reg 10)) = (keyPath (y.reg 10)) := by
  obtain ⟨sp₁,link₁,key₁,len₁,bytes₁⟩ := one.public_input left a
  obtain ⟨sp₂,link₂,key₂,len₂,bytes₂⟩ := two.public_input right d
  have pub : OwnedKey.RISCV64.PublicEq p₁ p₂ m₁ m₂ := by
    refine ⟨by rw [sp₁,sp₂,stack],link₁.trans link₂.symm,
      by rw [key₁,key₂,addr],len₁.trans len₂.symm,?_⟩
    intro k hk
    have fit : k < (word b (p+16)).toNat := by
      simp only [OwnedKey.RISCV64.input,len₁] at hk
      split at hk <;> omega
    exact (bytes₁ k fit).trans (bytes₂ k fit).symm
  have equal := _root_.RISCV64.discv5_owned_key.equal
  have trEq := equal.publicTrace _ _ _ _ _ _ _ _ _ one.entry two.entry pub one.done two.done
  have valEq := equal.disclosure _ _ _ _ _ _ _ _ _ one.entry two.entry pub one.done two.done
  have x₁ := one.after.regs.gprs 10
  have x₂ := two.after.regs.gprs 10
  rw [show readGpr o₁ 10 = (o₁.regs.get? .x10).map id from rfl,Option.map_id] at x₁
  rw [show readGpr o₂ 10 = (o₂.regs.get? .x10).map id from rfl,Option.map_id] at x₂
  exact ⟨trEq.1,congrArg keyPath (Option.some.inj (x₁.symm.trans (valEq.trans x₂)))⟩

end Discv5.Step.RISCV64
