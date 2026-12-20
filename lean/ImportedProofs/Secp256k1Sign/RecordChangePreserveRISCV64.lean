import ImportedProofs.Secp256k1Sign.RecordChangeEventFrame
import ImportedProofs.Secp256k1Sign.RecordChangeSaveRISCV64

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

private theorem reg_eq {z : Option Addr} {v : Addr} (eq : z.map id = some v) : z = some v := by
  rwa [Option.map_id] at eq

theorem Saved.registers (g : SaveGrant layout p s m) (h : Saved p s m n tr)
    (view : VirtualState layout n t) :
    t.pc = s.pc + 60 ∧ t.reg 2 = frameSP s ∧ t.reg 26 = s.reg 10 ∧
    t.reg 9 = s.reg 11 ∧ t.reg 18 = rootPtr s ∧ t.reg 19 = tmpPtr s := by
  have init := open_frame s
  have header : (openedState s).mem.read64 (s.reg 10 + 8) = rootPtr s := by
    apply Discv5.Reseed.RISCV64.read64_of_bytes
    exact fun j => preserved s _ (g.offHeader j)
  have reg (r : Reg) (ne : r ≠ 1#5) (nz : r ≠ 0#5) :
      readGpr m r = some ((openedState s).reg r) := by
    rw [g.mapped.regs.gprs]
    simp [saveCall,entryState,CPU.reg,CPU.put,nz,show 1 ≠ r.toNat from
      fun eq => ne (BitVec.eq_of_toNat_eq eq.symm)]
  have keep := h.2.2.2.1.protectedRegisters
  have r26 : t.reg 26 = (openedState s).reg 26 := by
    have value : n.regs.get? .x26 = some (t.reg 26) := reg_eq (view.regs.gprs 26)
    rw [keep .x26 (by decide)] at value
    exact Option.some.inj (value.symm.trans (reg_eq (reg 26 (by decide) (by decide))))
  have r9 : t.reg 9 = (openedState s).reg 9 := by
    have value : n.regs.get? .x9 = some (t.reg 9) := reg_eq (view.regs.gprs 9)
    rw [keep .x9 (by decide)] at value
    exact Option.some.inj (value.symm.trans (reg_eq (reg 9 (by decide) (by decide))))
  have r18 : t.reg 18 = (openedState s).reg 18 := by
    have value : n.regs.get? .x18 = some (t.reg 18) := reg_eq (view.regs.gprs 18)
    rw [keep .x18 (by decide)] at value
    exact Option.some.inj (value.symm.trans (reg_eq (reg 18 (by decide) (by decide))))
  have r19 : t.reg 19 = (openedState s).reg 19 := by
    have value : n.regs.get? .x19 = some (t.reg 19) := reg_eq (view.regs.gprs 19)
    rw [keep .x19 (by decide)] at value
    exact Option.some.inj (value.symm.trans (reg_eq (reg 19 (by decide) (by decide))))
  have sp : n.regs.get? .x2 = some (t.reg 2) := reg_eq (view.regs.gprs 2)
  exact ⟨Option.some.inj (view.regs.pc.symm.trans h.2.1),Option.some.inj (sp.symm.trans h.2.2.1),
    r26.trans init.scratch,r9.trans init.event,r18.trans (init.state.trans header),r19.trans init.temporary⟩

theorem Saved.event (g : SaveGrant layout p s m) (h : Saved p s m n tr)
    (view : VirtualState layout n t)
    (input : EventData s.mem.read8 s.mem.read64 (s.reg 11) req)
    (off : ∀ i < req.extent, Outside s (s.reg 11 + BitVec.ofNat 64 i))
    (visible : ∀ i < req.extent, layout.observed (s.reg 11 + BitVec.ofNat 64 i))
    (apart : ∀ i < req.extent, ∀ j < 1544,
      p.physical (s.reg 11 + BitVec.ofNat 64 i) ≠ p.physical (tmpPtr s + BitVec.ofNat 64 j)) :
    EventData t.mem.read8 t.mem.read64 (t.reg 9) req := by
  rw [(h.registers g view).2.2.2.1]
  apply input.move
  have transfer := h.1.2.2
  rw [pointer,(at_save g).dst,Option.getD_some] at transfer
  intro i hi
  let a := s.reg 11 + BitVec.ofNat 64 i
  have mapped {b : CPU} {k : RegisterMachine} (v : VirtualState layout k b) :
      virtualMemory p k a = b.mem.read8 a := by
    unfold virtualMemory
    rw [g.physical]
    exact v.ram _ (visible i hi)
  have same : (saveCall s).mem = (openedState s).mem := by simp [saveCall,entryState,CPU.put]
  exact (mapped view).symm.trans ((transfer.frame a (apart i hi)).trans
    ((mapped g.mapped).trans ((congrArg (fun mem : Memory => mem.read8 a) same).trans
      (preserved s a (off i hi)))))

end Discv5.RecordChange.RISCV64
