import ImportedProofs.Secp256k1Sign.WhoEffects
import ImportedProofs.Secp256k1Sign.WhoGateX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase)
open Discv5.IDVerify.X86_64.CallerABI (returnPC Returned)
open Discv5.RequestFind.X86_64 (Authority)

set_option maxRecDepth 48000
set_option maxHeartbeats 2400000

variable {a : Authority} {l : LinkLayout} {s t v : Cpu} {i : Input} {xs : List RequestFind.X86_64.Access}

open Crypto.HMACSHA256.X86_64 (frame_saved_outside frame_saved_memory store64_outside)
open Crypto.X86_64 (byteView_read)

theorem Launch.preserve (start : Launch a l s i)
    (run : Lookup.Ran a (target l s.rip .findRequest) (s.regs.rsp - 64) (s.rip + 29)
      i (toLookup l s) t xs)
    (check : Decision s.rip i t v)
    (outside : ∀ q, held i q ∨ i.layout.actions.Contains q →
      48 ≤ (q - savedBase s).toNat ∧ 8 ≤ (q - (s.regs.rsp - 64)).toNat ∧
      ¬(RequestFind.X86_64.stack (toLookup l s)).Contains q)
    (initial : ∀ q, held i q ∨ i.layout.actions.Contains q → (byteView s.mem).read8 q = i.mem.read8 q) :
    ∀ q, held i q ∨ i.layout.actions.Contains q → (byteView v.mem).read8 q = i.mem.read8 q := by
  intro q hit
  apply Eq.trans _ (initial q hit)
  obtain ⟨_,_,_,_,_,_,mem,_⟩ := entry_shape l s start.live start.targetOK
  obtain ⟨off,push,free⟩ := outside q hit
  rw [check.mem,byteView_read,byteView_read,run.safe.2 _ free,mem,
    store64_outside _ _ _ _ push,← frame_saved_memory .entry]
  exact frame_saved_outside .entry s _ off

theorem Gate.idle {code : Crypto.Baseline.Address → Prop} {l : LinkLayout} (h : Gate s i v)
    (skip : waiting i = none) (valid : i.layout.Valid i.send)
    (kept : ∀ q, held i q ∨ i.layout.actions.Contains q → (byteView v.mem).read8 q = i.mem.read8 q)
    (live : s.ms = none) (target : canonical (returnPC s) = true) :
    let z := execute (block l .exit) v
    v.rip = s.rip + 593 ∧ Correct i code (byteView z.mem) ∧ Returned s v z ∧ z.mem = v.mem := by
  obtain ⟨pc,_,ret,mem⟩ := h.ignore skip live target l
  refine ⟨pc,?_,ret,mem⟩
  dsimp only
  rw [mem]
  exact correct_idle skip ⟨valid.state.1,fun q hit => kept q (.inl (.inl hit))⟩
    ⟨valid.actions.1,fun q hit => kept q (.inr hit)⟩

end Discv5.OnWhoareyou.X86_64
