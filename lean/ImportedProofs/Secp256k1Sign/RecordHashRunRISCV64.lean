import ImportedProofs.Secp256k1Sign.RecordContentRISCV64
import ImportedProofs.Secp256k1Sign.RecordHashed

namespace Discv5.RecordBuild.RISCV64
open Discv5.Baseline (Address)
set_option maxRecDepth 42000
set_option maxHeartbeats 3500000

variable {state work base : Address} {l : LinkLayout} {x : Input}

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState NativeEffects)
open Discv5.Copy.RISCV64 (Placement)
open Discv5.Hash.RISCV64 (HashSchedule HashNativeRun NativeEntry HashReturn hashReference
  complete_hash_run hashObservations wrapperStack wrapperFrame keccakFootprint KeccakVirtualCall
  DigestTrace DigestReady ChildFootprint)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

variable {s t u : CPU} {m v : RegisterMachine} {layout : TranslatedMemory}
  {p : Placement} {linked : Discv5.Hash.RISCV64.LinkedImage} {schedule : HashSchedule layout p.ordinary linked s}
  {events : List Access}

def scratch (s : CPU) (q : Address) : Prop :=
  (wrapperStack s).Contains q ∨
    (⟨wrapperFrame s + 0xfffffffffffffe50#64,432⟩ : Crypto.Baseline.Region).Contains q

theorem keccak_frame {child raw : CPU} {footprint : ChildFootprint}
    (selected : s.reg 13 = 1) (ready : DigestReady linked s child)
    (ran : DigestTrace layout p.ordinary linked s schedule child footprint m raw events v) :
    footprint.stack = ⟨wrapperFrame s + 0xfffffffffffffe50#64,432⟩ ∧
    footprint.output = ⟨s.reg 12,32⟩ := by
  cases ran with
  | sha sel => rw [selected] at sel;contradiction
  | keccak k =>
    change (⟨k.cpu.reg 2 + 0xfffffffffffffe50#64,432⟩ : Crypto.Baseline.Region) = _ ∧
      (⟨k.cpu.reg 11,32⟩ : Crypto.Baseline.Region) = _
    rw [ready.stack,ready.output]
    exact ⟨rfl,rfl⟩

def outsideHash (s : CPU) (q : Address) :=
  ¬scratch s q ∧ ¬(⟨s.reg 12,32⟩ : Crypto.Baseline.Region).Contains q

/-- Sail observes bytes. Keep the original permission cells outside the two
    stack frames and the digest, using the proved byte frame of the hash call. -/
noncomputable def hashView (s t : CPU) : CPU := by
  classical
  exact {t with mem := {t.mem with cells := fun q =>
    if (outsideHash s q) then s.mem.cells q else (s.mem.write8 q (t.mem.read8 q)).cells q}}

theorem hashView_bytes (frame : ∀ q, outsideHash s q → t.mem.read8 q = s.mem.read8 q) (q : Address) :
    (hashView s t).mem.read8 q = t.mem.read8 q := by
  classical
  by_cases off : outsideHash s q
  · rw [frame q off]
    apply Crypto.ARM64.Imported.read8_of_cell
    simp [hashView,off]
  · simp [hashView,off,Arm64.Memory.read8,Arm64.Memory.write8]

theorem hashView_permissions (s t : CPU) : Discv5.Reseed.RISCV64.SamePermission s (hashView s t) := by
  classical
  intro q
  by_cases off : outsideHash s q
  · simp [hashView,off,Arm64.Memory.perm]
  cases h : s.mem.cells q with
  | none => simp [hashView,off,Arm64.Memory.perm,Arm64.Memory.write8,Arm64.Memory.rawPerm,h]
  | some pair =>
    obtain ⟨opt,byte⟩ := pair
    cases opt <;> simp [hashView,off,Arm64.Memory.perm,Arm64.Memory.write8,Arm64.Memory.rawPerm,h,Arm64.Perm.rwx]

theorem hashView_result (view : VirtualState layout v t) (done : HashReturn s t (hashReference s))
    (frame : ∀ q, outsideHash s q → t.mem.read8 q = s.mem.read8 q) :
    VirtualState layout v (hashView s t) ∧ HashReturn s (hashView s t) (hashReference s) := by
  refine ⟨⟨⟨view.regs.pc,view.regs.gprs⟩,fun q h => (view.ram q h).trans (hashView_bytes frame q).symm⟩,
    done.returns,done.sp,done.saved,done.status,?_⟩
  rw [← done.digest]
  apply Vector.ext
  intro i hi
  simp only [Crypto.ARM64.Imported.memoryBytes32,Vector.getElem_ofFn,hashView_bytes frame]

theorem digest_loans (grant : NativeEntry layout p.ordinary p linked s m)
    (selected : s.reg 13 = 1) : Discv5.Hash.RISCV64.DigestLoans layout p.ordinary linked s m where
  sha sel := by rw [selected] at sel; contradiction
  keccak sel child native ready view sys ram := by
    obtain ⟨authority,loan,outer,apart,physical⟩ := grant.digest.keccak sel
    have access := Discv5.Hash.RISCV64.keccak_loan sel ready loan apart
    rw [← Discv5.Hash.RISCV64.keccak_footprint_matches sel ready] at outer
    exact ⟨authority,access,physical child native ready view sys ram access,
      outer.to_live grant.geometry ready grant.digest.slotAccess⟩

theorem keccak_run (grant : NativeEntry layout p.ordinary p linked s m)
    (plan : HashSchedule layout p.ordinary linked s) (selected : s.reg 13 = 1) :
    ∃ v t events, HashNativeRun layout p.ordinary linked s plan m events v ∧
      VirtualState layout v t ∧ SystemRegistersAgree m v ∧ RAMFrame p.ordinary m v ∧
      HashReturn s t (hashReference s) ∧
      ∀ q, outsideHash s q → t.mem.cells q = s.mem.cells q := by
  obtain ⟨before,after,final,child,raw,footprint,events,setup,digest,ready,finish,view,sys,ram,result,frame⟩ :=
    complete_hash_run grant.geometry grant.code grant.executable grant.pc grant.count grant.returnEven
      grant.platform grant.view grant.copy (digest_loans grant selected) plan
  obtain ⟨stk,dst⟩ := keccak_frame (p := p) selected ready digest
  rw [stk,dst] at frame
  obtain ⟨mapped,returned⟩ := hashView_result view result (fun q off =>
    frame q (fun hit => off.1 (.inl hit)) (fun hit => off.1 (.inr hit)) off.2)
  refine ⟨final,_,hashObservations linked s events,.performed setup digest ready finish,
    mapped,sys,ram,returned,?_⟩
  intro q off
  simp [hashView,off]

end Discv5.RecordBuild.RISCV64
