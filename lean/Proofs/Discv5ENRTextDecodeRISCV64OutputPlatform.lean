import Proofs.Discv5ENRTextDecodeRISCV64DecodeInputPlatform
import Proofs.Discv5ENRTextDecodeRISCV64Emit

noncomputable section

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement)
open Discv5.ENREndpoint.RISCV64 (OrdinaryWrite writeRAM writeRAM_outside)
open Discv5.StoreBE.RISCV64 (OrdinaryByteWrite patchRAM patchRAM_outside)

structure OutputPlatform (p : Placement) (s : Machine) (base input output : Address) : Prop
    extends LinuxPlatform p s base input output where
  descriptorWrite : ∀ t, RamFrame p s t output → ∀ i : Nat, (i = 8 ∨ i = 16) → 24 ≤ (capacityWord p s output).toNat →
    OrdinaryWrite t (output + BitVec.ofNat 64 i) (p.physical (output + BitVec.ofNat 64 i)) 8
  descriptorContiguous : ∀ i : Nat, (i = 8 ∨ i = 16) → 24 ≤ (capacityWord p s output).toNat → ∀ j < 8,
    p.physical (output + BitVec.ofNat 64 (i + j)) =
      p.physical (output + BitVec.ofNat 64 i) + BitVec.ofNat 64 j
  payloadWrite : ∀ t, RamFrame p s t output → ∀ i : Nat, 24 + i < (capacityWord p s output).toNat →
    OrdinaryByteWrite t (output+24#64 + BitVec.ofNat 64 i) (p.physical (output+24#64 + BitVec.ofNat 64 i))

private theorem byte_frame {p : Placement} {s t : Machine} {out : Address}
    (f : RamFrame p s t out) (physical : Address) (byte : BitVec 8) (grant : WritableByte p s out physical) :
    RamFrame p s (patchRAM t physical byte) out := by
  refine ⟨f.registers,f.tags,f.effects,f.cycles,f.choices,?_⟩
  intro a outside
  exact (patchRAM_outside t physical byte a.toNat (fun eq =>
    outside ((BitVec.eq_of_toNat_eq eq).symm ▸ grant))).trans (f.outside a outside)

private theorem word_frame {p : Placement} {s t : Machine} {out : Address}
    (f : RamFrame p s t out) (physical value : Address)
    (grant : ∀ i < 8, WritableByte p s out (physical + BitVec.ofNat 64 i)) :
    RamFrame p s (writeRAM t physical 8 value) out := by
  refine ⟨f.registers,f.tags,f.effects,f.cycles,f.choices,?_⟩
  intro a outside
  exact (writeRAM_outside t physical a 8 value (fun i hi eq => outside (eq.symm ▸ grant i hi))).trans (f.outside a outside)

private theorem descriptor_frame {p : Placement} {s t : Machine} {base input output : Address}
    (platform : OutputPlatform p s base input output) (frame : RamFrame p s t output)
    (i : Nat) (metadata : i = 8 ∨ i = 16) (fit : 24 ≤ (capacityWord p s output).toNat) (value : Address) :
    RamFrame p s (writeRAM t (p.physical (output + BitVec.ofNat 64 i)) 8 value) output := by
  apply word_frame frame
  intro j hj
  exact .inr ⟨i + j,by omega,by omega,(platform.descriptorContiguous i metadata fit j hj).symm⟩

private theorem payload_frame {p : Placement} {s t : Machine} {output : Address}
    (frame : RamFrame p s t output)
    (i : Nat) (fit : 24 + i < (capacityWord p s output).toNat) (value : BitVec 8) :
    RamFrame p s (patchRAM t (p.physical (output+24#64 + BitVec.ofNat 64 i)) value) output := by
  apply byte_frame frame
  apply Or.inr
  refine ⟨24 + i,by omega,fit,?_⟩
  rw [BitVec.add_assoc,BitVec.ofNat_add]

private theorem metadata_aligned {a : Address} (aligned : a.toNat % 8 = 0) (i : Nat)
    (offset : i = 8 ∨ i = 16) : (a + BitVec.ofNat 64 i).toNat % 8 = 0 := by
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),
    Nat.add_mod,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),aligned]
  rcases offset with rfl | rfl <;> rfl

theorem publish_from_platform {p : Placement} {s t : Machine} {base input output endPointer : Address}
    (platform : OutputPlatform p s base input output) (frame : RamFrame p s t output)
    (pc : t.regs.get? .PC = some (base+306#64)) (outputReg : GPR.x18.get t = some output)
    (endReg : GPR.x20.get t = some endPointer) (fit : 24 ≤ (capacityWord p s output).toNat) :
    PublishGrant p t base output endPointer ∧ RamFrame p s (metadataPublished p t base output endPointer) output := by
  have a : RamFrame p s (metadataOffset t base) output := frame.writeLinear .x5 24 (base+308#64) rfl
  have aStage := a.writeRegister .nextPC (base+312#64) rfl
  have b : RamFrame p s (metadataOffsetWritten p t base output) output :=
    (descriptor_frame platform aStage 8 (.inl rfl) fit 24).writeRegister .PC (base+312#64) rfl
  have c : RamFrame p s (metadataStart p t base output) output :=
    b.writeLinear .x5 (output+24#64) (base+316#64) rfl
  let length := endPointer-(output+24#64)
  have d : RamFrame p s (metadataCount p t base output endPointer) output :=
    c.writeLinear .x5 length (base+320#64) rfl
  have dStage := d.writeRegister .nextPC (base+324#64) rfl
  have e : RamFrame p s (metadataCountWritten p t base output endPointer) output :=
    (descriptor_frame platform dStage 16 (.inr rfl) fit length).writeRegister .PC (base+324#64) rfl
  let linux := platform.toLinuxPlatform
  exact ⟨⟨⟨linux.execution frame,pc⟩,outputReg,endReg,linux.execution a,
    metadata_aligned linux.extents.outputAligned 8 (.inl rfl),platform.descriptorWrite _ aStage 8 (.inl rfl) fit,
    linux.execution b,linux.execution c,linux.execution d,
    metadata_aligned linux.extents.outputAligned 16 (.inr rfl),platform.descriptorWrite _ dStage 16 (.inr rfl) fit,
    linux.execution e⟩,e.writeLinear .x10 0 (base+326#64) rfl⟩

theorem emit_from_platform {p : Placement} {s t : Machine} {base input output value bits : Address}
    {i : Nat} (platform : OutputPlatform p s base input output) (frame : RamFrame p s t output)
    (pc : t.regs.get? .PC = some (base+292#64)) (held : GPR.x22.get t = some bits)
    (acc : GPR.x21.get t = some value) (ptr : GPR.x20.get t = some (output+24#64 + BitVec.ofNat 64 i))
    (fit : 24 + i < (capacityWord p s output).toNat) :
    let current := output+24#64 + BitVec.ofNat 64 i
    EmitGrant p t base value bits current ∧ RamFrame p s (emitted p t base value bits current) output := by
  intro current
  have a : RamFrame p s (emitCount t base bits) output := frame.writeLinear .x22 (bits-8#64) (base+294#64) rfl
  have b : RamFrame p s (emitShifted t base value bits) output :=
    a.writeLinear .x6 (emitValue value bits) (base+298#64) rfl
  have staged := b.writeRegister .nextPC (base+302#64) rfl
  have c : RamFrame p s (emitStored p t base value bits current) output :=
    (payload_frame staged i fit ((emitValue value bits).truncate 8)).writeRegister .PC (base+302#64) rfl
  have d : RamFrame p s (emitAdvanced p t base value bits current) output :=
    c.writeLinear .x20 (current+1#64) (base+304#64) rfl
  let linux := platform.toLinuxPlatform
  have ready := d.writeRegister .nextPC (base+306#64) rfl
  exact ⟨⟨⟨linux.execution frame,pc⟩,held,acc,ptr,linux.execution a,linux.execution b,
    platform.payloadWrite _ staged i fit,linux.execution c,linux.execution d,
    even_code_target linux.entryAlignment 212 (by decide),(linux.profile _ ready).1⟩,
    (ready.writeRegister .nextPC (base+212#64) rfl).writeRegister .PC (base+212#64) rfl⟩

end Discv5.ENRTextDecode.RISCV64
