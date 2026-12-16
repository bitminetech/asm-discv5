import ImportedProofs.Discv5PacketEncode.ARM64RegKeep
import Proofs.Discv5CopyARM64Replay

namespace Discv5.PacketEncode.ARM64

open Discv5.Baseline Arm64
open Discv5.NodeFind.ARM64 (keptMachine)

set_option maxRecDepth 25000
set_option maxHeartbeats 2800000

structure AccessKept (m n : Memory) : Prop where
  perm : ∀ q, n.perm q = m.perm q
  materialized : ∀ q, m.isLazyFree q = false → n.isLazyFree q = false

structure Ambient (s t : State) : Prop where
  platform : keptMachine t = keptMachine s
  reserved : t.readReg64 (.gpr 18) = s.readReg64 (.gpr 18)
  access : AccessKept s.mem t.mem

variable {s t u : State} {m n v : Memory}

theorem AccessKept.refl (m : Memory) : AccessKept m m :=
  ⟨fun _ => rfl,fun _ h => h⟩

theorem AccessKept.trans (first : AccessKept m n) (second : AccessKept n v) : AccessKept m v :=
  ⟨fun q => (second.perm q).trans (first.perm q),
    fun q h => second.materialized q (first.materialized q h)⟩

theorem AccessKept.byte (m : Memory) (a : Addr) (b : BitVec 8) :
    AccessKept m (m.write8 a b) := by
  refine ⟨fun q => StoreBE.ARM64.write8_perm m a q b,?_⟩
  intro q prior
  by_cases eq : q = a
  · subst q
    simp only [Memory.isLazyFree,Memory.write8,Memory.rawPerm]
    cases m.cells a with
    | none => rfl
    | some cell =>
      obtain ⟨permission,value⟩ := cell
      cases permission <;> rfl
  · simpa [Memory.isLazyFree,Memory.write8,eq] using prior

theorem AccessKept.bytes (m : Memory) (a : Addr) (bs : List (BitVec 8)) :
    AccessKept m (m.writeBytes a bs) := by
  induction bs generalizing m a with
  | nil => exact .refl _
  | cons b bs ih => exact (byte m a b).trans (ih _ _)

theorem Ambient.refl (s : State) : Ambient s s := ⟨rfl,rfl,.refl _⟩

theorem Ambient.trans (first : Ambient s t) (second : Ambient t u) : Ambient s u :=
  ⟨second.platform.trans first.platform,second.reserved.trans first.reserved,
    first.access.trans second.access⟩

open Discv5.Copy.ARM64

theorem copy_ambient (proof : Equal Copy.ARM64.requirements) {tr} (effect : CopyEffect s t tr) :
    Ambient s t := by
  have h := proof.termination
  simp only [Copy.ARM64.requirements] at h
  obtain ⟨_,_,_,_,_,_,unique,_⟩ := h s effect.entry
  obtain ⟨v,path,ret,keep,mem,_⟩ := wholeCall effect.entry.cursor rfl
  have called : Completed s v _ :=
    ⟨path,ret,(kept_status keep).trans effect.entry.cursor.live.running⟩
  have same := (unique _ _ effect.run).1.trans (unique _ _ called).1.symm
  refine ⟨(by have eq := congrArg keptMachine effect.keep; exact eq),
    (by have eq := congrArg (fun r : State => r.readReg64 (.gpr 18)) effect.keep; exact eq),?_⟩
  rw [same,mem]
  exact .bytes _ _ _

theorem sequence_ambient (proof : Equal StoreBE.ARM64.requirements)
    {base tr} (effect : SequenceEffect base s t tr) : Ambient s t := by
  have h := proof.concurrency
  simp only [StoreBE.ARM64.requirements] at h
  have memory : t.mem = s.mem.writeBytes (StoreBE.ARM64.output s).base
      (StoreBE.encode (s.readReg64 .x1) (StoreBE.ARM64.output s).size) :=
    ((h base s t _ tr effect.entry effect.run).1 [] (by simp)).symm
  refine ⟨(by have eq := congrArg keptMachine effect.keep; exact eq),
    (by have eq := congrArg (fun r : State => r.readReg64 (.gpr 18)) effect.keep; exact eq),?_⟩
  rw [memory]
  exact .bytes _ _ _

end Discv5.PacketEncode.ARM64
