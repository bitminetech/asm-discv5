import ImportedProofs.Discv5PacketEncode.RISCV64RegKeep
import ImportedProofs.Discv5ReseedRISCV64.CopyPlan
import Proofs.Discv5StoreBERISCV64Contract

namespace Discv5.PacketEncode.RISCV64

open LeanRV64D
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Reseed.RISCV64 (Populated put_populated copy_loop_populated actual_copy_plan copy_system_stable)
open Discv5.Bucket.RISCV64 (Placement advanceData)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.LogDistance.RISCV64 (Machine)
open Crypto.RISCV64.SailPort (SystemRegistersAgree IsSystemRegister)

set_option maxRecDepth 30000
set_option maxHeartbeats 4500000

structure Ambient (p : Placement) (s t : Machine) : Prop where
  system : SystemRegistersAgree s t
  gp : t.regs.get? .x3 = s.regs.get? .x3
  tp : t.regs.get? .x4 = s.regs.get? .x4
  live : Populated s → Populated t
  ram : RAMFrame p.ordinary s t
  tags : t.tags = s.tags
  output : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choice : t.choiceState = s.choiceState

variable {s t u : Machine} {p : Placement}

theorem Ambient.refl (p : Placement) (s : Machine) : Ambient p s s :=
  ⟨fun _ _ => rfl,rfl,rfl,id,.refl _ _,rfl,rfl,rfl,rfl⟩

theorem Ambient.trans (first : Ambient p s t) (second : Ambient p t u) : Ambient p s u :=
  ⟨first.system.trans second.system,second.gp.trans first.gp,second.tp.trans first.tp,
    fun h => second.live (first.live h),first.ram.trans second.ram,second.tags.trans first.tags,
    second.output.trans first.output,second.cycles.trans first.cycles,second.choice.trans first.choice⟩

theorem copy_ambient {base tr} (effect : CopyEffect (copyPlacement p) base s t tr) :
    Ambient p s t := by
  have k := effect.keep
  refine ⟨copy_system_stable k,k.protectedRegisters .x3 rfl,k.protectedRegisters .x4 rfl,?_,
    effect.ram,k.tags,k.effects,k.counter,k.choice⟩
  intro h
  rw [actual_copy_plan effect.entry effect.run]
  exact copy_loop_populated _ _ _ _ _ _ _ h

open Discv5.StoreBE.RISCV64

private theorem live_reg {m : Machine} (next : Address) (r : Register) (v : RegisterType r)
    (h : Populated m) : Populated (advanceData m next r v) :=
  put_populated _ _ _ (put_populated _ _ _ (put_populated _ _ _ h))

private theorem live_jump {m : Machine} (a b : Address) (h : Populated m) :
    Populated (put (put (put m .nextPC a) .nextPC b) .PC b) :=
  put_populated _ _ _ (put_populated _ _ _ (put_populated _ _ _ h))

private theorem live_iter (layout : StoreBE.RISCV64.Placement) (base ptr value : Address)
    (n : Nat) (m : Machine) (h : Populated m) :
    Populated (iterationPlan layout m base ptr value n).2 := by
  have h1 := put_populated _ .PC (base+8#64) (put_populated _ .nextPC (base+8#64) h)
  have h2 := live_reg (base+10#64) .x5 (StoreBE.bitCount n) h1
  have h3 := live_reg (base+14#64) .x6 (value >>> ((StoreBE.bitCount n).toNat % 64)) h2
  have h4 := put_populated _ .PC (base+18#64) (put_populated _ .nextPC (base+18#64) h3)
  have h5 := live_reg (base+20#64) .x10 (ptr+1#64) h4
  exact live_jump (base+22#64) (base+4#64) h5

private theorem live_loop (layout : StoreBE.RISCV64.Placement) (base value linkAddr : Address)
    (n : Nat) (m : Machine) (ptr : Address) (h : Populated m) :
    Populated (loopPlan layout base value linkAddr n m ptr).2 := by
  induction n generalizing m ptr with
  | zero => exact live_jump (base+24#64) linkAddr (live_jump (base+8#64) (base+22#64) h)
  | succ n ih =>
    exact ih _ (ptr+1#64) (live_iter layout base ptr value n m h)

private theorem sequence_live {layout : StoreBE.RISCV64.Placement} {base tr}
    (effect : SequenceEffect layout base s t tr) (h : Populated s) :
    Populated t := by
  have e := effect.entry
  have original := fetchedCall_tagged e.ram e.loaded e.codeAligned e.imageFit e.outputFit
    e.atEntry e.outputRegister e.valueRegister e.lengthRegister e.linkRegister e.linkAligned e.length
  let done := callPlan layout base (pointer s) (inputValue s) (link s) (output s).size s
  change StatePath base s (publicTrace base (pointer s) (output s).size) done.1 done.2 ∧ _ ∧
    done.2.regs.get? .PC = some (link s) ∧ _ at original
  obtain ⟨path,_,returned,_⟩ := original
  have first : ∀ event ∈ publicTrace base (pointer s) (output s).size, event.pc ≠ link s := by
    intro event seen eq
    obtain ⟨i,limit,pc⟩ := trace_pcs seen
    apply e.returnOutside
    rw [← eq,pc]
    have fit : base.toNat + 24 ≤ 2^64 := e.imageFit
    have sum : base.toNat + i < 2^64 := by omega
    have small : i < 2^64 := by omega
    unfold Region.Contains codeRegion
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt sum]
    change base.toNat ≤ base.toNat + i ∧ base.toNat + i < base.toNat + 24
    omega
  have call := effect.run
  rw [(retires_first_unique call.retires path.forget call.returns returned call.first first).1]
  exact live_loop layout base (inputValue s) (link s) (output s).size _ (pointer s)
    (live_reg (base+4#64) .x5 (StoreBE.bitCount (output s).size) h)

private theorem system_fixed : ∀ r : Register, IsSystemRegister r →
    StoreBE.RISCV64.WritableRegister r = false := by
  intro r
  cases r <;> first | exact fun _ => rfl | decide

theorem sequence_ambient {p : Discv5.Bucket.RISCV64.Placement} {base tr} (effect : SequenceEffect (seqPlacement p) base s t tr) :
    Ambient p s t := by
  have k := effect.keep
  refine ⟨?_,k.protectedRegisters .x3 rfl,k.protectedRegisters .x4 rfl,sequence_live effect,
    effect.ram,k.tags,k.effects,k.counter,k.choice⟩
  intro r outside
  exact k.protectedRegisters r (system_fixed r outside)

end Discv5.PacketEncode.RISCV64
