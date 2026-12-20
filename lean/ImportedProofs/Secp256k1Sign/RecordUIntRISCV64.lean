import ImportedProofs.Secp256k1Sign.RecordSavedRISCV64
import Equal.Discv5RLPUIntRISCV64

namespace Discv5.RecordBuild.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)
open Discv5.StoreBE.RISCV64 (Placement)
open Discv5.RLPUInt.RISCV64 (textRegion pointer inputValue link Entry CodeLoaded LinuxBoundary output result)

set_option maxRecDepth 30000
set_option maxHeartbeats 1500000
attribute [local irreducible] openedState

def sequenceBase (l : LinkLayout) := linkedAddress l + relative l .sequence
def sequenceResume (l : LinkLayout) := linkedAddress l + 0x28

theorem sequence_geometry (l : LinkLayout) :
    (textRegion (sequenceBase l)).Valid ∧ (sequenceBase l).toNat % 4 = 0 ∧
      (sequenceResume l).toNat % 2 = 0 ∧ ¬(textRegion (sequenceBase l)).Contains (sequenceResume l) := by
  cases l <;> simp only [Discv5.Baseline.Region.Valid, Discv5.Baseline.Region.Contains] <;> decide +kernel

structure AtSequence (l : LinkLayout) (s : CPU) (m : RegisterMachine) : Prop where
  pc : m.regs.get? .PC = some (sequenceBase l)
  stack : m.regs.get? .x2 = some (frameSP s)
  dst : m.regs.get? .x10 = some (frameSP s + 112)
  seq : m.regs.get? .x11 = some (s.mem.read64 (s.reg 10 + 104))
  ret : m.regs.get? .x1 = some (sequenceResume l)

theorem at_sequence {l : LinkLayout} {s : CPU} {m : RegisterMachine} {layout : TranslatedMemory}
    (pc : s.pc = linkedAddress l)
    (apart : ∀ j < 8, ∀ i < 104, s.reg 10 + 104 + BitVec.ofNat 64 j ≠ frameSP s + BitVec.ofNat 64 i)
    (view : VirtualState layout m (sequenceCPU l s)) : AtSequence l s m := by
  have gpr10 := view.regs.gprs 10
  have gpr11 := view.regs.gprs 11
  have gpr1 := view.regs.gprs 1
  have gpr2 := view.regs.gprs 2
  rw [show readGpr m 10 = (m.regs.get? .x10).map id from rfl, Option.map_id, id_eq] at gpr10
  rw [show readGpr m 11 = (m.regs.get? .x11).map id from rfl, Option.map_id, id_eq] at gpr11
  rw [show readGpr m 1 = (m.regs.get? .x1).map id from rfl, Option.map_id, id_eq] at gpr1
  rw [show readGpr m 2 = (m.regs.get? .x2).map id from rfl, Option.map_id, id_eq] at gpr2
  have regs (t : CPU) :
      let next := entryState .sequence l (linkedAddress l) t
      next.reg 2 = t.reg 2 ∧ next.reg 10 = t.reg 10 ∧ next.reg 11 = t.reg 11 ∧ next.reg 1 = t.pc + 4 := by
    simp (config := {decide := true}) [CPU.reg, CPU.put, CPU.advance, entryState]
  obtain ⟨sp,dst,seq,ret⟩ := regs (openedState s)
  unfold sequenceCPU at gpr1 gpr2 gpr10 gpr11
  rw [ret,(entry_effect s).pc, pc, BitVec.add_assoc] at gpr1
  rw [sp,(entry_effect s).stack] at gpr2
  rw [dst,(entry_effect s).payload] at gpr10
  rw [seq,entry_sequence s apart] at gpr11
  exact ⟨view.regs.pc,gpr2,gpr10,gpr11,gpr1⟩

theorem AtSequence.entry {l : LinkLayout} {s : CPU} {m : RegisterMachine} {p : Placement}
    (atCall : AtSequence l s m)
    (aligned : (frameSP s).toNat % 16 = 0) (space : (frameSP s).toNat + 2224 ≤ 2^64)
    (code : CodeLoaded p (sequenceBase l) m) (back : p.executable (sequenceResume l))
    (platform : LinuxBoundary p m (textRegion (sequenceBase l)) (output m)) :
    Entry p m (sequenceBase l) := by
  have ptr : pointer m = frameSP s + 112 := by simp [pointer,atCall.dst]
  have ret : link m = sequenceResume l := by simp [link,atCall.ret]
  have endOK : (output m).base.toNat + (output m).size < 2 ^ 64 := by
    have limit := RLPUInt.reference_bound (inputValue m)
    simp only [output,result,ptr,BitVec.toNat_add]
    change ((frameSP s).toNat + 112) % 2^64 + (RLPUInt.reference (inputValue m)).length < 2^64
    rw [Nat.mod_eq_of_lt (show (frameSP s).toNat + 112 < 2^64 by omega)]
    exact Nat.lt_of_lt_of_le (by omega : (frameSP s).toNat + 112 +
      (RLPUInt.reference (inputValue m)).length < (frameSP s).toNat + 2224) space
  obtain ⟨valid,start,resume,separate⟩ := sequence_geometry l
  refine ⟨atCall.pc,start,valid,Nat.le_of_lt endOK,endOK,code,?_,?_,⟨_,atCall.stack,aligned⟩,?_,?_,?_,?_,platform⟩
  · rw [ptr,atCall.dst]
  · simp [inputValue,atCall.seq]
  · rw [ret,atCall.ret]
  · rwa [ret]
  · rwa [ret]
  · rwa [ret]

end Discv5.RecordBuild.RISCV64
