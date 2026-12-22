import ImportedProofs.Secp256k1Sign.WhoKey
import ImportedProofs.Secp256k1Sign.WhoDrawX86_64
import ImportedProofs.Secp256k1Sign.InitPublicKeyX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (Environment byteView)
open Crypto.Baseline (BorrowScope)
open Discv5.Imported.Secp256k1PublicKey.X86_64 (PublicEntry)
open Discv5.Init.X86_64.KeyCall
open Discv5.Imported.Secp256k1PublicKey.ARM64 (compressedAt)

set_option maxRecDepth 20000
set_option maxHeartbeats 900000
attribute [local irreducible] keyContext publicKey ephemeral

variable {i j : Input} {idx : Nat} {p : BitVec 64}
variable {s t u : Cpu} {left right : BorrowScope}

theorem key_pair (h : Entry p s (keyContext i) left) (k : Entry p t (keyContext j) right)
    (cpu : PublicEntry s t) (pub : ControlPublic i j) (w : waiting i = some idx)
    (envS : Environment left) (envT : Environment right) (tickS tickT : Nat) :
    ∃ tr u v, Return h envS tickS u tr ∧ Return k envT tickT v tr ∧ tr.length ≤ budget :=
  pair_validity h k (pub.key_validity w) cpu envS envT tickS tickT

theorem key_return {h : Entry p s (keyContext i) left} {env tick tr} (l : LinkLayout)
    (base : Val) (link : s.mem.readSize .q (s.regs.get .rsp) = base + 101)
    (targetOK : canonical (base + 593) = true) (r : Return h env tick u tr) :
    KeyOutcome i (u.regs.get .rax) (compressedAt (byteView u.mem) (s.regs.get .rsi)) ∧
    let t := execute (block l (.test .key)) u
    t.rip = base + (if (publicKey (ephemeral i)).isSome then 110 else 593) ∧
      t.ms = none ∧ t.regs = u.regs ∧ t.mem = u.mem ∧ t.flags.df = u.flags.df := by
  have ok := key_outcome (i := i) (status := u.regs.get .rax)
    (data := compressedAt (byteView u.mem) (s.regs.get .rsi)) r.result
  obtain ⟨answer,post⟩ := r.post
  refine ⟨ok,?_⟩
  have status : u.regs.rax = 0 ↔ (publicKey (ephemeral i)).isSome = true := KeyResult.status ok
  have checked := key_check l u base post.live (post.continuation.trans link) targetOK
  simp only [status] at checked
  exact checked

end Discv5.OnWhoareyou.X86_64
