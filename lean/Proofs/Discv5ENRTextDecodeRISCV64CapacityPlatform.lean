import Proofs.Discv5ENRTextDecodeRISCV64FrontPlatform

noncomputable section

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement)

theorem capacity_count_frame {p : Placement} {s t : Machine} {base output length : Address}
    (frame : RamFrame p s t output) :
    RamFrame p s (afterCapacityStatus t base length) output := by
  have a : RamFrame p s (afterCapacityLiteral t base) output := frame.writeLinear .x5 3 (base+434#64) rfl
  have b : RamFrame p s (afterCapacityMultiply t base length) output :=
    a.writeLinear .x5 (length*3#64) (base+438#64) rfl
  have bounce : RamFrame p s (afterCapacityBounce t base length) output :=
    ((b.writeRegister .nextPC (base+440#64) rfl).writeRegister .nextPC (base+180#64) rfl)
      |>.writeRegister .PC (base+180#64) rfl
  have c : RamFrame p s (afterCapacityCount t base length) output :=
    bounce.writeLinear .x5 (decodedCount length) (base+184#64) rfl
  exact c.writeLinear .x10 1 (base+186#64) rfl

theorem capacity_count_from_platform {p : Placement} {s t : Machine} {base input output length : Address}
    (platform : LinuxPlatform p s base input output) (frame : RamFrame p s t output)
    (pc : t.regs.get? .PC = some (base+432#64)) (count : GPR.x19.get t = some length) :
    CapacityCountGrant p t base length := by
  have a : RamFrame p s (afterCapacityLiteral t base) output := frame.writeLinear .x5 3 (base+434#64) rfl
  have b : RamFrame p s (afterCapacityMultiply t base length) output :=
    a.writeLinear .x5 (length*3#64) (base+438#64) rfl
  have bounce : RamFrame p s (afterCapacityBounce t base length) output :=
    ((b.writeRegister .nextPC (base+440#64) rfl).writeRegister .nextPC (base+180#64) rfl)
      |>.writeRegister .PC (base+180#64) rfl
  have c : RamFrame p s (afterCapacityCount t base length) output :=
    bounce.writeLinear .x5 (decodedCount length) (base+184#64) rfl
  exact ⟨⟨platform.execution frame,pc⟩,count,
    platform.execution a,platform.execution b,even_code_target platform.entryAlignment 180 (by decide),
    (platform.profile _ (b.writeRegister .nextPC (base+440#64) rfl)).1,
    platform.execution bounce,platform.execution c⟩

private theorem capacity_frames {p : Placement} {s t : Machine} {base output capacity : Address}
    (frame : RamFrame p s t output) :
    RamFrame p s (capacityLoaded t base capacity) output ∧
    RamFrame p s (capacityHeader t base capacity) output ∧
    RamFrame p s (capacityFirst t base capacity) output ∧
    RamFrame p s (capacityPayload t base capacity) output := by
  have a : RamFrame p s (capacityLoaded t base capacity) output := frame.writeLinear .x6 capacity (base+190#64) rfl
  have b : RamFrame p s (capacityHeader t base capacity) output :=
    a.writeLinear .x17 24 (base+192#64) rfl
  have c : RamFrame p s (capacityFirst t base capacity) output :=
    b.branch (base+196#64) (base+326#64) (decide (capacity.toNat < 24) = true)
  exact ⟨a,b,c,c.writeLinear .x6 (capacity-24#64) (base+198#64) rfl⟩

theorem capacity_frame {p : Placement} {s t : Machine} {base output capacity needed : Address}
    (frame : RamFrame p s t output) :
    RamFrame p s (capacityFinal t base capacity needed) output := by
  obtain ⟨_,_,first,sub⟩ := capacity_frames (base:=base) (capacity:=capacity) frame
  unfold capacityFinal
  split
  · exact first
  · exact sub.branch (base+202#64) (base+326#64)
      (decide ((capacity-24#64).toNat < needed.toNat) = true)

theorem capacity_from_platform {p : Placement} {s t : Machine} {base input output : Address}
    (platform : LinuxPlatform p s base input output) (frame : RamFrame p s t output)
    (pc : t.regs.get? .PC = some (base+186#64)) (dest : GPR.x18.get t = some output) :
    CapacityGrant p t base output (capacityWord p s output) := by
  let capacity := capacityWord p s output
  obtain ⟨a,b,c,d⟩ := capacity_frames (base:=base) (capacity:=capacity) frame
  have staged := frame.writeRegister .nextPC (base+190#64) rfl
  have aligned := platform.extents.outputAligned
  have bytes := platform.outputWord staged
  exact ⟨⟨platform.execution frame,pc⟩,dest,aligned,
    platform.read _ staged output 8 (.inr rfl) aligned (.inr (.inl ⟨rfl,rfl⟩)),bytes,
    platform.execution a,platform.execution b,even_code_target platform.entryAlignment 326 (by decide),
    (platform.profile _ (b.writeRegister .nextPC (base+196#64) rfl)).1,
    fun _ => platform.execution c,fun _ => platform.execution d,
    fun _ => (platform.profile _ (d.writeRegister .nextPC (base+202#64) rfl)).1⟩

theorem decode_start_from_platform {p : Placement} {s t : Machine} {base input output : Address}
    (platform : LinuxPlatform p s base input output) (frame : RamFrame p s t output)
    (pc : t.regs.get? .PC = some (base+202#64)) (dest : GPR.x18.get t = some output) :
    DecodeStartGrant p t base output := by
  have a : RamFrame p s (defaultDecodeStatus t base) output := frame.writeLinear .x10 5 (base+204#64) rfl
  have b : RamFrame p s (initialOutput t base output) output :=
    a.writeLinear .x20 (output+24#64) (base+208#64) rfl
  have c : RamFrame p s (initialAccumulator t base output) output :=
    b.writeLinear .x21 0 (base+210#64) rfl
  exact ⟨⟨platform.execution frame,pc⟩,dest,platform.execution a,platform.execution b,platform.execution c⟩

end Discv5.ENRTextDecode.RISCV64
