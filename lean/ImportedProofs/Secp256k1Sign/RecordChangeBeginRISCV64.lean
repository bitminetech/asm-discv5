import ImportedProofs.Secp256k1Sign.RecordChangePreserveRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeRunsRISCV64

namespace Discv5.RecordChange.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (read8_write64_outside_ne)
open Discv5.Baseline (Region)
open Discv5.RecordBuild.Change
open Discv5.Copy.RISCV64
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)

set_option maxRecDepth 40000
set_option maxHeartbeats 3000000


variable {layout : TranslatedMemory} {p : Placement} {s t : CPU} {m n : RegisterMachine}
    {tr : List Copy.RISCV64.Access} {req : Request}
open Discv5.RecordBuild (StateInput Input stateAt)

variable {x : Input} {sk : Vector UInt8 32}

structure AfterSave (s t : CPU) (x : Input) (req : Request) (sk : Vector UInt8 32) : Prop where
  pc : t.pc = s.pc + 60
  regs : t.reg 2 = frameSP s ∧ t.reg 26 = s.reg 10 ∧
    t.reg 9 = s.reg 11 ∧ t.reg 18 = rootPtr s ∧ t.reg 19 = tmpPtr s
  event : EventData t.mem.read8 t.mem.read64 (t.reg 9) req
  data : StateInput s.mem (t.reg 18) x sk
  order : x.entries.Pairwise SetEndpoint.KeyBefore
  stable : Same (window t.mem.read8 (t.reg 18)) (stateAt s.mem (t.reg 18))
  backup : Snapshot (stateAt s.mem (t.reg 18)) (window t.mem.read8 (t.reg 19))

theorem Saved.begin (g : SaveGrant layout p s m) (h : Saved p s m n tr)
    (view : VirtualState layout n t)
    (input : EventData s.mem.read8 s.mem.read64 (s.reg 11) req)
    (off : ∀ i < req.extent, Outside s (s.reg 11 + BitVec.ofNat 64 i))
    (visible : ∀ i < req.extent, layout.observed (s.reg 11 + BitVec.ofNat 64 i))
    (apart : ∀ i < req.extent, ∀ j < 1544,
      p.physical (s.reg 11 + BitVec.ofNat 64 i) ≠ p.physical (tmpPtr s + BitVec.ofNat 64 j))
    (journal : ∀ i < 1544, layout.observed (tmpPtr s + BitVec.ofNat 64 i))
    (data : StateInput s.mem (rootPtr s) x sk) (order : x.entries.Pairwise SetEndpoint.KeyBefore) :
    AfterSave s t x req sk := by
  have regs := h.registers g view
  have payload := h.event g view input off visible apart
  have root := regs.2.2.2.2.1
  have tmp := regs.2.2.2.2.2
  refine ⟨regs.1,regs.2,payload,?_,order,?_,?_⟩
  · rw [root];exact data
  · rw [root]
    intro i hi
    refine Eq.trans ?_ (h.2.2.2.2.2 i hi)
    unfold window virtualMemory
    rw [g.physical]
    exact (view.ram _ (g.visible i hi)).symm
  · rw [root,tmp]
    intro i hi
    refine Eq.trans ?_ (h.2.2.2.2.1 i hi)
    unfold window virtualMemory
    rw [g.physical]
    exact (view.ram _ (journal i hi)).symm

end Discv5.RecordChange.RISCV64
