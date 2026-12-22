import ImportedProofs.Secp256k1Sign.WhoEffects
import ImportedProofs.Secp256k1Sign.WhoGateARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.RecordChange.ARM64 (StackSaved)

set_option maxRecDepth 50000
set_option maxHeartbeats 2200000

variable {l : LinkLayout} {s t v : State} {i : Input} {xs : List RequestFind.ARM64.Access}

open Crypto.HMACSHA256.ARM64 (frameMem writeWords_outside)

theorem Launch.preserve (start : Launch l s i)
    (run : Lookup.Ran () (target l s.pc .findRequest) (s.sp - 96) (s.pc + 40)
      i (toLookup l s) t xs)
    (check : Decision s.pc i t v)
    (outside : ∀ q, held i q ∨ i.layout.actions.Contains q →
      96 ≤ (q - (s.sp - 96)).toNat ∧
      ¬(RequestFind.ARM64.stack (toLookup l s)).Contains q)
    (initial : ∀ q, held i q ∨ i.layout.actions.Contains q → s.mem.read8 q = i.mem.read8 q) :
    ∀ q, held i q ∨ i.layout.actions.Contains q → v.mem.read8 q = i.mem.read8 q := by
  intro q hit
  apply Eq.trans _ (initial q hit)
  obtain ⟨_,_,_,_,_,_,mem,_⟩ := entry_shape l s start.save
  obtain ⟨off,free⟩ := outside q hit
  rw [check.mem]
  apply (read8_of_cell q (run.safe.2.1 q free)).trans
  rw [mem]
  exact read8_of_cell q (writeWords_outside _ _ _ 12 _ off)

theorem Gate.idle {code : Crypto.Baseline.Address → Prop} {l : LinkLayout} (h : Gate s i v)
    (skip : waiting i = none) (valid : i.layout.Valid i.send)
    (kept : ∀ q, held i q ∨ i.layout.actions.Contains q → v.mem.read8 q = i.mem.read8 q)
    (aligned : v.sp &&& 15#64 = 0#64)
    (readable : ∀ b : Fin 12, v.mem.canRead (v.sp + BitVec.ofNat 64 (8 * b.val)) 8 = true)
    :
    let z := runDecoded (block l .exit) v
    v.pc = s.pc + 556 ∧ Correct i code z.mem ∧ RecordBuild.ARM64.Returned s z ∧ z.mem = v.mem := by
  obtain ⟨pc,_,ret,mem⟩ := h.ignore skip aligned readable l
  refine ⟨pc,?_,ret,mem⟩
  dsimp only
  rw [mem]
  exact correct_idle skip ⟨valid.state.1,fun q hit => kept q (.inl (.inl hit))⟩
    ⟨valid.actions.1,fun q hit => kept q (.inr hit)⟩

end Discv5.OnWhoareyou.ARM64
