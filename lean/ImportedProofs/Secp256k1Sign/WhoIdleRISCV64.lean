import ImportedProofs.Secp256k1Sign.WhoEffects
import ImportedProofs.Secp256k1Sign.WhoGateRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeSaveRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.RequestFind.RISCV64 (OwnedPhysical)

set_option maxRecDepth 48000
set_option maxHeartbeats 3600000

variable {a : TranslatedMemory} {p : Placement} {l : LinkLayout} {s t v : CPU}
  {i : Input} {m n : RegisterMachine} {xs : List RequestFind.RISCV64.Access}



theorem Launch.preserve (start : Launch a p l s m i)
    (run : Lookup.Ran p (target l s.pc .findRequest) (frameSP s) (s.pc + 38) i m n xs)
    (view : VirtualState a n t) (check : Decision s.pc i t (dispatch i t))
    (outside : ∀ q, held i q ∨ i.layout.actions.Contains q →
      RecordChange.RISCV64.Outside s q ∧ a.observed q ∧ ¬OwnedPhysical p m (a.backing q))
    (initial : ∀ q, held i q ∨ i.layout.actions.Contains q → s.mem.read8 q = i.mem.read8 q) :
    ∀ q, held i q ∨ i.layout.actions.Contains q → (dispatch i t).mem.read8 q = i.mem.read8 q := by
  intro q hit
  apply Eq.trans _ (initial q hit)
  obtain ⟨_,_,_,_,_,_,mem⟩ := entry_shape l s
  obtain ⟨off,seen,free⟩ := outside q hit
  rw [check.mem,← view.ram q seen,run.safe.2 _ free,start.view.ram q seen,mem]
  have keep := RecordChange.RISCV64.preserved s q off
  rw [(RecordChange.RISCV64.open_frame s).memory] at keep
  exact keep

theorem Gate.idle {code : Crypto.Baseline.Address → Prop} (h : Gate s i v)
    (skip : waiting i = none) (valid : i.layout.Valid i.send)
    (kept : ∀ q, held i q ∨ i.layout.actions.Contains q → v.mem.read8 q = i.mem.read8 q)
    (even : s.reg 1 &&& ~~~(1#64) = s.reg 1) :
    let z := RecordChange.RISCV64.exitState v
    v.pc = s.pc + 510 ∧ Correct i code z.mem ∧
    RecordChange.RISCV64.WrapperReturnABI s z ∧ z.mem = v.mem := by
  obtain ⟨pc,_,ret,mem⟩ := h.ignore skip even
  refine ⟨pc,?_,ret,mem⟩
  dsimp only
  rw [mem]
  exact correct_idle skip ⟨valid.state.1,fun q hit => kept q (.inl (.inl hit))⟩
    ⟨valid.actions.1,fun q hit => kept q (.inr hit)⟩

end Discv5.OnWhoareyou.RISCV64
