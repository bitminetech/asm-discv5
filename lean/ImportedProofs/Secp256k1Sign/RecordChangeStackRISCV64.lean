import ImportedProofs.Secp256k1Sign.RecordChangeRetain
import ImportedProofs.Secp256k1Sign.RecordChangeSaveRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeFinishRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeAdjustRISCV64

namespace Discv5.RecordChange.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (read8_write64_outside_ne)
open Discv5.Baseline (Region)
open Discv5.RecordBuild.Change (Same Snapshot window)
open Discv5.Copy.RISCV64
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)

set_option maxRecDepth 40000
set_option maxHeartbeats 3000000

open Discv5.RecordBuild.Change

variable {s t v : CPU} {live : Addr → Prop}

theorem Saved.frame {layout : TranslatedMemory} {p : Placement} {m n : RegisterMachine} {tr}
    (g : SaveGrant layout p s m) (h : Saved p s m n tr) (view : VirtualState layout n t)
    (visible : ∀ q, live q → layout.observed q)
    (gp : v.reg 3 = s.reg 3) (tp : v.reg 4 = s.reg 4)
    (span : covers live (frameSP s) 104)
    (apart : ∀ a, live a → ∀ j < 1544, p.physical a ≠ p.physical (tmpPtr s + BitVec.ofNat 64 j))
    (keep : Retained live t.mem.read8 v.mem.read8) : StackSaved s v := by
  have transfer := h.1.2.2
  rw [pointer,(at_save g).dst,Option.getD_some] at transfer
  refine ⟨?_,gp,tp⟩
  intro i hi
  have access := span i hi
  refine (keep _ access).trans ?_
  let a := frameSP s + BitVec.ofNat 64 i
  have mapped {b : CPU} {k : RegisterMachine} (w : VirtualState layout k b) :
      virtualMemory p k a = b.mem.read8 a := by
    unfold virtualMemory
    rw [g.physical]
    exact w.ram _ (visible _ access)
  have same : (saveCall s).mem = (openedState s).mem := by simp [saveCall,entryState,CPU.put]
  exact (mapped view).symm.trans ((transfer.frame a (apart a access)).trans
    ((mapped g.mapped).trans (congrArg (fun mem : Memory => mem.read8 a) same)))

theorem adjust_retains (up : Bool) (s : CPU)
    (off : ∀ a, live a → ∀ j : Fin 8, a ≠ s.reg 18 + 104 + BitVec.ofNat 64 j.val) :
    Retained live s.mem.read8 (RecordBuild.RISCV64.execute (adjust up) s).mem.read8 := by
  rw [(adjust_effect up s).2.1]
  exact Retained.store _ _ _ off

end Discv5.RecordChange.RISCV64
