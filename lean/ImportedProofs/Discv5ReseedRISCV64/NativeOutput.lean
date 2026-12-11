import ImportedProofs.Discv5ReseedRISCV64.Whole

namespace Discv5.Reseed.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (memoryBytes32)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

def physicalDigest (layout : TranslatedMemory) (keyAddress : Addr)
    (m : RegisterMachine) : Vector (BitVec 8) 32 :=
  Vector.ofFn fun i => m.mem[(layout.backing (keyAddress + BitVec.ofNat 64 i.val)).toNat]?.getD 0

theorem physicalDigest_view {layout : TranslatedMemory} {keyAddress : Addr}
    {m : RegisterMachine} {out : CPU} (view : VirtualState layout m out)
    (mapped : ∀ i : Fin 32, layout.observed (keyAddress + BitVec.ofNat 64 i.val)) :
    physicalDigest layout keyAddress m = memoryBytes32 out.mem keyAddress := by
  unfold physicalDigest memoryBytes32
  congr 1
  exact funext fun i => view.ram _ (mapped i)

theorem nativeReseed_physical {layout : TranslatedMemory} {p : CopyLayout} {which : LinkedImage}
    {base : Addr} {s : CPU} {m : RegisterMachine} (entry : ReseedEntry layout p which base s m)
    (mapped : ∀ i : Fin 32, layout.observed (key s + BitVec.ofNat 64 i.val)) :
    ∃ final out, ReseedRun which base m final ∧ VirtualState layout final out ∧
      out.pc = s.reg 1 ∧ out.reg 2 = s.reg 2 ∧
      (∀ slot ∈ saveLocations, slot.1 ≠ 0 → out.reg slot.1 = s.reg slot.1) ∧
      physicalDigest layout (key s) final = (reseedReference s).map UInt8.toBitVec ∧
      SystemRegistersAgree m final ∧ RAMFrame layout.owned m final := by
  obtain ⟨final,out,run,view,pc,sp,saved,digest,system,frame⟩ := nativeReseed entry
  exact ⟨final,out,run,view,pc,sp,saved,(physicalDigest_view view mapped).trans digest,system,frame⟩

/-- The 208-byte wrapper frame and its adjacent 480-byte SHA frame lie
below the original SP. Only the 32-byte key field may change outside them. -/
def reseedWritable (s : CPU) (virtual : Addr) : Prop :=
  (∃ i < 688, virtual = s.reg 2 - 688#64 + BitVec.ofNat 64 i) ∨
  (∃ i < 32, virtual = key s + BitVec.ofNat 64 i)

def physicalReseedWritable (layout : TranslatedMemory) (s : CPU) (physical : Addr) : Prop :=
  ∃ virtual, reseedWritable s virtual ∧ layout.backing virtual = physical

structure ReseedFootprint (layout : TranslatedMemory) (s : CPU) : Prop where
  stackAvailable : 688 ≤ (s.reg 2).toNat
  keyObserved : ∀ i : Fin 32, layout.observed (key s + BitVec.ofNat 64 i.val)
  ownership : ∀ physical, layout.owned physical → physicalReseedWritable layout s physical

theorem nativeReseed_owned {layout : TranslatedMemory} {p : CopyLayout} {which : LinkedImage}
    {base : Addr} {s : CPU} {m : RegisterMachine} (entry : ReseedEntry layout p which base s m)
    (footprint : ReseedFootprint layout s) :
    ∃ final out, ReseedRun which base m final ∧ VirtualState layout final out ∧
      out.pc = s.reg 1 ∧ out.reg 2 = s.reg 2 ∧
      (∀ slot ∈ saveLocations, slot.1 ≠ 0 → out.reg slot.1 = s.reg slot.1) ∧
      physicalDigest layout (key s) final = (reseedReference s).map UInt8.toBitVec ∧
      SystemRegistersAgree m final ∧ RAMFrame (physicalReseedWritable layout s) m final := by
  obtain ⟨final,out,run,view,pc,sp,saved,digest,system,frame⟩ :=
    nativeReseed_physical entry footprint.keyObserved
  exact ⟨final,out,run,view,pc,sp,saved,digest,system,
    fun physical outside => frame physical (fun owned => outside (footprint.ownership physical owned))⟩

end Discv5.Reseed.RISCV64
