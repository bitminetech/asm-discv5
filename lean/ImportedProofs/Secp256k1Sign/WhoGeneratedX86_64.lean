import ImportedProofs.Secp256k1Sign.WhoGenerated
import ImportedProofs.Secp256k1Sign.WhoPointX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView byteView_read)
open Discv5.Init.X86_64.KeyCall

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
attribute [local irreducible] keyContext publicKey ephemeral

variable {s u v : Cpu} {i : Input} {j : Nat} {l : LinkLayout}

theorem PointCall.generated {scope} (h : PointCall l s i j u)
    {entry : Entry (target l s.rip .publicKey) u (keyContext i) scope}
    {env tick events} (r : Return entry env tick v events)
    (targetOK : canonical (s.rip + 593) = true)
    (keep : ∀ p, held i p → ¬(pointArea i).Contains p →
      scope.protected p ∧ ¬entry.authority.writable p) :
    let z := execute (block l (.test .key)) v
    z.rip = s.rip + (if (publicKey (ephemeral i)).isSome then 110 else 593) ∧
    Active s i j z ∧ Generated i (byteView u.mem) (byteView z.mem) (z.regs.get .rax) ∧
    z.mem = v.mem := by
  obtain ⟨result,pc,live,regs,mem,_⟩ := key_return l s.rip h.back targetOK r
  rw [show u.regs.get .rsi = _ from h.output] at result
  generalize execute (block l (.test .key)) v = z at *
  refine ⟨pc,?_,?_,mem⟩
  · constructor
    · rw [regs]
      apply r.post.stack.trans
      rw [show u.regs.get .rsp = _ from h.stack]
      simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
      rfl
    · exact live
    · rw [regs]; exact (r.post.saved 0).trans h.slot
    · rw [regs]; exact (r.post.saved 1).trans h.state
    · rw [regs]; exact (r.post.saved 4).trans h.challenge
    · rw [regs]; exact (r.post.saved 5).trans h.work
  · rw [mem,regs]
    refine ⟨result,?_⟩
    intro p seen off
    obtain ⟨visible,away⟩ := keep p seen off
    rw [byteView_read,byteView_read]
    exact r.ran.readOnly p visible away

end Discv5.OnWhoareyou.X86_64
