import Requirements.Discv5ReseedRISCV64

namespace Discv5.Reseed.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Baseline (Requirements Equal)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 24000
set_option maxHeartbeats 8000000

theorem nativeABI_of_views {layout : TranslatedMemory} {s out : CPU} {m final : RegisterMachine}
    (start : VirtualState layout m s) (exit : VirtualState layout final out)
    (pc : out.pc = s.reg 1) (sp : out.reg 2 = s.reg 2)
    (saved : ∀ slot ∈ saveLocations, slot.1 ≠ 0 → out.reg slot.1 = s.reg slot.1) :
    NativeABI m final := by
  refine ⟨?_,?_,?_⟩
  · rw [exit.regs.pc, start.regs.gprs, pc]
  · rw [exit.regs.gprs,start.regs.gprs,sp]
  · intro slot present live
    rw [exit.regs.gprs,start.regs.gprs,saved slot present live]

theorem serial_contract {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {p : CopyLayout} {which : LinkedImage} {base : Addr} {s : CPU} {m final : RegisterMachine}
    (entry : NativeEntry layout ordinary p which base s m) (run : ReseedRun which base m final) :
    NativeABI m final ∧
      physicalDigest layout (key s) final = (reseedReference s).map UInt8.toBitVec ∧
      SystemRegistersAgree m final ∧ RAMFrame (physicalReseedWritable layout s) m final := by
  obtain ⟨expected,out,checked,view,pc,sp,saved,digest,system,frame⟩ :=
    nativeReseed_owned entry.serial entry.footprint
  have same := ReseedRun.deterministic run checked
  subst final
  exact ⟨nativeABI_of_views entry.serial.initial view pc sp saved,digest,system,frame⟩

theorem scheduled_contract {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {p : CopyLayout} {which : LinkedImage} {base : Addr} {s : CPU} {m : RegisterMachine}
    (entry : NativeEntry layout ordinary p which base s m) (schedule : ReseedSchedule layout ordinary) :
    ∃ final trace, ScheduledReseedRun layout ordinary p which base schedule m trace final ∧
      ReseedTraceShape which base s trace ∧ NativeABI m final ∧
      physicalDigest layout (key s) final = (reseedReference s).map UInt8.toBitVec ∧
      SystemRegistersAgree m final ∧ RAMFrame ordinary m final ∧ NativeEffects m final := by
  obtain ⟨final,out,trace,run,shape,view,pc,sp,saved,digest,system,frame⟩ :=
    nativeReseed_scheduled entry.serial entry.exterior schedule entry.footprint
  exact ⟨final,trace,run,shape,nativeABI_of_views entry.serial.initial view pc sp saved,
    digest,system,frame,run.nativeEffects⟩

theorem baseline : Equal requirements where
  reference := by
    refine ⟨reseed_matches_fips,?_⟩
    intro layout ordinary p which base s m final entry run
    exact (serial_contract entry run).2.1
  abi := by
    intro layout ordinary p which base s m final entry run
    exact (serial_contract entry run).1
  memorySafety := by
    constructor
    · intro layout ordinary p which base s m final entry run
      exact (serial_contract entry run).2.2.2
    · intro layout ordinary p which base s m plan entry
      obtain ⟨final,trace,run,_,_,_,_,frame,_⟩ := scheduled_contract entry plan
      exact ⟨final,trace,run,frame⟩
  termination := by
    constructor
    · intro layout ordinary p which base s m entry
      obtain ⟨final,_,run,_⟩ := nativeReseed_owned entry.serial entry.footprint
      exact ⟨final,run⟩
    · exact fun _ _ _ _ _ => ReseedRun.deterministic
  concurrency := by
    intro layout ordinary p which base s m plan entry
    obtain ⟨final,trace,run,shape,abi,digest,_,frame,_⟩ := scheduled_contract entry plan
    exact ⟨final,trace,run,shape,abi,digest,frame⟩
  publicTrace := by
    intro layout ordinary p which base s t m n plan other ea eb publicData
    obtain ⟨left,first,lrun,ltrace,_⟩ := scheduled_contract ea plan
    obtain ⟨right,second,rrun,rtrace,_⟩ := scheduled_contract eb other
    exact ⟨left,right,first,lrun,(ltrace.public rtrace publicData).symm ▸ rrun⟩
  disclosure := by
    intro layout ordinary p which base s t m n left right ea eb disclosed la rb
    rw [(serial_contract ea la).2.1,(serial_contract eb rb).2.1]
    unfold reseedReference
    rw [disclosed]
  timing := by
    intro cost layout ordinary p which base s t m n plan other ea eb publicData
    obtain ⟨left,first,lrun,ltrace,_⟩ := scheduled_contract ea plan
    obtain ⟨right,second,rrun,rtrace,_⟩ := scheduled_contract eb other
    exact ⟨left,right,first,second,lrun,rrun,ltrace.timing rtrace publicData cost⟩
  effects := by
    constructor
    · intro layout ordinary p which base s m final entry run
      exact (serial_contract entry run).2.2.1
    · exact fun _ _ _ _ _ _ _ _ _ h => h.nativeEffects

end Discv5.Reseed.RISCV64

theorem RISCV64.discv5_reseed.equal :
    Discv5.Baseline.Equal Discv5.Reseed.RISCV64.requirements :=
  Discv5.Reseed.RISCV64.baseline
