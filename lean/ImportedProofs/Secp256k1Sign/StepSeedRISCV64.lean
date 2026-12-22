import ImportedProofs.Secp256k1Sign.InitSeedNativeRISCV64
import ImportedProofs.Secp256k1Sign.StepSeed
import Equal.Discv5ReseedRISCV64

namespace Discv5.Step.RISCV64

open Discv5.Init.RISCV64 (SeedFootprint SeedApart initReseed_scheduled)
open Discv5.Reseed.RISCV64

set_option maxHeartbeats 1500000
set_option maxRecDepth 22000

open Crypto.RISCV64 (CPU)

theorem seed_message {s : CPU} {c : Input}
    (input : SeedInput s.mem (Discv5.Reseed.RISCV64.key s) (s.reg 11) c) :
    reseedReference s = Reseed.reference c.key c.tick.entropy := by
  have k : oldKey s = c.key := input.key.vector
  have e : entropy s = c.tick.entropy := input.entropy.vector
  rw [reseedReference,reseedMessage,reseedBytes,k,e]
  rfl

theorem seed_run {layout ordinary p which base s m final} {c : Input}
    (entry : NativeEntry layout ordinary p which base s m) (done : ReseedRun which base m final)
    (input : SeedInput s.mem (Discv5.Reseed.RISCV64.key s) (s.reg 11) c) :
    physicalDigest layout (Discv5.Reseed.RISCV64.key s) final = (Reseed.reference c.key c.tick.entropy).map UInt8.toBitVec := by
  have h := _root_.RISCV64.discv5_reseed.equal.reference.2 _ _ _ _ _ _ _ _ entry done
  rw [seed_message input] at h
  exact h

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.LinuxRAM (RAMFrame)

namespace Reseeding

variable {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {p : CopyLayout} {which : LinkedImage} {base : Addr} {s t : CPU}
    {m n : RegisterMachine} {a b : Input}

structure Entry (layout : TranslatedMemory) (ordinary : Addr → Prop)
    (p : CopyLayout) (which : LinkedImage) (base : Addr) (s : CPU) (m : RegisterMachine) : Prop where
  serial : ReseedEntry layout p which base s m
  exterior : ReseedPeerEntry layout ordinary p which base s m
  footprint : SeedFootprint layout s

structure Return (layout : TranslatedMemory) (ordinary : Addr → Prop)
    (p : CopyLayout) (which : LinkedImage) (base : Addr) (s : CPU)
    (m : RegisterMachine) (a : Input) (plan : ReseedSchedule layout ordinary)
    (trace : ReseedObservation) (out : CPU) (final : RegisterMachine) : Prop where
  scheduled : ScheduledReseedRun layout ordinary p which base plan m trace final
  shape : ReseedTraceShape which base s trace
  view : VirtualState layout final out
  pc : out.pc = s.reg 1
  sp : out.reg 2 = s.reg 2
  saved : ∀ slot ∈ saveLocations, slot.1 ≠ 0 → out.reg slot.1 = s.reg slot.1
  digest : physicalDigest layout (Discv5.Reseed.RISCV64.key s) final = (Reseed.reference a.key a.tick.entropy).map UInt8.toBitVec
  system : SystemRegistersAgree m final
  frame : RAMFrame ordinary m final
  effects : NativeEffects m final
  rights : Discv5.Reseed.RISCV64.SamePermission s out
  globals : ∀ j : Reg, j = 3 ∨ j = 4 → out.reg j = s.reg j
  outside : ∀ q, SeedApart layout p which base s q → out.mem.read8 q = s.mem.read8 q

theorem run (entry : Entry layout ordinary p which base s m)
    (input : SeedInput s.mem (Discv5.Reseed.RISCV64.key s) (s.reg 11) a)
    (plan : ReseedSchedule layout ordinary) :
    ∃ tr out final, Return layout ordinary p which base s m a plan tr out final := by
  obtain ⟨final,out,trace,ran,shape,view,pc,sp,saved,digest,system,frame,rights,globals,outside⟩ :=
    initReseed_scheduled entry.serial entry.exterior plan entry.footprint
  rw [seed_message input] at digest
  exact ⟨trace,out,final,ran,shape,view,pc,sp,saved,digest,system,frame,ran.nativeEffects,rights,globals,outside⟩

theorem pair (left : Entry layout ordinary p which base s m)
    (right : Entry layout ordinary p which base t n)
    (h : SeedInput s.mem (Discv5.Reseed.RISCV64.key s) (s.reg 11) a) (k : SeedInput t.mem (Discv5.Reseed.RISCV64.key t) (t.reg 11) b)
    (pub : SameReseedPublic s t) (x y : ReseedSchedule layout ordinary) :
    ∃ tr u v f g, Return layout ordinary p which base s m a x tr u f ∧
      Return layout ordinary p which base t n b y tr v g := by
  obtain ⟨tr,u,f,first⟩ := run left h x
  obtain ⟨other,v,g,second⟩ := run right k y
  have same := first.shape.public second.shape pub
  exact ⟨tr,u,v,f,g,first,same.symm ▸ second⟩

end Reseeding

end Discv5.Step.RISCV64
