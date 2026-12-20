import ImportedProofs.Discv5ReseedRISCV64.PostCopy
import ImportedProofs.Discv5ReseedRISCV64.LinuxControl
import Proofs.Discv5CopyRISCV64Presence
import Proofs.Discv5ZeroRISCV64Presence

namespace Discv5.RecordChange.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.RISCV64 (RegisterSlots RegistersPresent)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 30000
set_option maxHeartbeats 4800000

variable {layout : TranslatedMemory} {m n : RegisterMachine} {s : CPU}
    {ordinary : Addr → Prop} {back : Addr}

noncomputable def projection (layout : TranslatedMemory) (n : RegisterMachine) (s : CPU) : CPU :=
  projectedCPU n (projectedMemory layout n s.mem)

structure Projected (layout : TranslatedMemory) (ordinary : Addr → Prop)
    (m n : RegisterMachine) (s : CPU) : Prop where
  mapped : VirtualState layout n (projection layout n s)
  same : SamePermission s (projection layout n s)
  gp : (projection layout n s).reg 3 = s.reg 3
  tp : (projection layout n s).reg 4 = s.reg 4
  system : SystemRegistersAgree m n
  ram : RAMFrame ordinary m n
  effects : NativeEffects m n

theorem registers_populated (h : RegisterSlots m n) (before : RegistersAgree m s) :
    Populated n := by
  intro r
  have existsBefore : (readGpr m r).isSome = true := by rw [before.gprs];rfl
  unfold readGpr at existsBefore ⊢
  split
  · rfl
  · rename_i ne
    rw [if_neg ne,Option.isSome_map] at existsBefore
    rw [Option.isSome_map]
    refine h _ ?_ existsBefore
    rw [show r = BitVec.ofNat 5 r.toNat by simp]
    have lt := r.isLt
    generalize r.toNat = i at lt ⊢
    change i < 32 at lt
    interval_cases i <;> decide

theorem project (v : VirtualState layout m s) (pc : n.regs.get? .PC = some back)
    (live : RegisterSlots m n)
    (gp : n.regs.get? .x3 = m.regs.get? .x3)
    (tp : n.regs.get? .x4 = m.regs.get? .x4)
    (system : SystemRegistersAgree m n) (ram : RAMFrame ordinary m n)
    (effects : NativeEffects m n) : Projected layout ordinary m n s := by
  refine ⟨⟨⟨?_,?_⟩,fun _ seen => (projected_read seen).symm⟩,
    fun p => (projected_permissions_rwx _ _ _ p).symm,?_,?_,system,ram,effects⟩
  · change n.regs.get? .PC = some ((n.regs.get? .PC).getD 0)
    rw [pc]
    rfl
  · intro r
    unfold projection
    rw [projected_reg]
    have present := registers_populated live v.regs r
    cases found : readGpr n r with
    | none => simp [found] at present
    | some => rfl
  · unfold projection
    rw [projected_reg]
    have eq : readGpr n 3 = readGpr m 3 := congrArg (Option.map id) gp
    rw [eq,v.regs.gprs]
    rfl
  · unfold projection
    rw [projected_reg]
    have eq : readGpr n 4 = readGpr m 4 := congrArg (Option.map id) tp
    rw [eq,v.regs.gprs]
    rfl

theorem copy_projection {p : Copy.RISCV64.Placement} {base tr}
    (entry : Copy.RISCV64.Entry p base m) (run : Copy.RISCV64.Call base m n tr)
    (v : VirtualState layout m s) : Projected layout p.ordinary m n s := by
  have kept := (_root_.RISCV64.discv5_copy.equal.abi _ _ _ _ _ entry run).1
  have ram := (_root_.RISCV64.discv5_copy.equal.memorySafety _ _ _ _ _ entry run).2.2.2.2
  exact project v run.returns (fun r _ => RegistersPresent.copy entry run r)
    (kept.protectedRegisters _ rfl) (kept.protectedRegisters _ rfl) (copy_system_stable kept)
    ram ⟨kept.effects,kept.tags,kept.choice,kept.counter⟩

end Discv5.RecordChange.RISCV64
