import Requirements.Discv5RecordChangeRISCV64
import Equal.Discv5RecordBuildRISCV64

namespace Discv5.RecordChange.RISCV64

open Discv5.Baseline (Address)
open Discv5.RecordBuild
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.RISCV64
open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)
open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory NativeEffects VirtualState SamePermission)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 48000
set_option maxHeartbeats 4200000
attribute [local irreducible] RecordBuild.reference RecordBuild.signature Change.wire

variable {p : Parameters} {a b : Invocation p} {u v : ResultState}

theorem Public.refl (a : Invocation p) : Public a a :=
  ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,fun _ => rfl⟩

theorem Public.paired (h : Public a b) :
    ∃ u v, Ran a u ∧ Ran b v ∧ trace a u = trace b v ∧
      Agrees a u ∧ Agrees b v ∧ SameOutput a b u v := by
  obtain ⟨same,back,release⟩ := h
  obtain ⟨m,n,f,g,first,second,calls,left,right⟩ := a.caller.execute_pair b.caller same release
  obtain ⟨r,one⟩ := left.result
  obtain ⟨s,two⟩ := right.result
  obtain ⟨seen,output⟩ := r.receipt.public s.receipt same back one two release
  refine ⟨⟨f,m,first,calls⟩,⟨g,n,second,calls⟩,left,right,?_,r.receipt.effect,s.receipt.effect,output⟩
  exact congrArg₂ Prod.mk (congrArg (path p.request.endpoint) release.route_eq)
    (congrArg (fun events => (events,calls)) seen)

theorem Invocation.run (a : Invocation p) : ∃ z, Ran a z ∧ Agrees a z := by
  obtain ⟨z,_,run,_,_,agreement,_⟩ := (Public.refl a).paired
  exact ⟨z,run,agreement⟩

theorem Ran.returns (h : Ran a u) : Returns a u := by
  have r := (Execution.result h).1
  exact ⟨r.receipt.exit,r.native.mapped,r.native.system⟩

theorem Ran.safe (h : Ran a u) : Safe a u := by
  have native := (Execution.result h).1.native
  have safety := Execution.safe h
  exact ⟨a.caller.entry.text.code,safety.1,safety.2,native.ram,native.permission⟩

theorem Ran.bounded (h : Ran a u) : Bounded a u := by
  obtain ⟨_,_,_,d,_,run⟩ := h
  exact ⟨_,_,_,d,run,run.bound⟩

theorem Ran.concurrent (h : Ran a u) : Concurrent a u := (Execution.safe h).1

theorem Ran.no_os (h : Ran a u) : NoOS a u := (Execution.result h).1.native.effects

end Discv5.RecordChange.RISCV64

namespace RISCV64.discv5_record_change

open Discv5.RecordChange.RISCV64

private theorem equal_core : Discv5.Baseline.Equal requirements where
  reference := fun _ a => a.run
  abi := by
    intro p a
    obtain ⟨z,h,_⟩ := a.run
    exact ⟨z,h,h.returns⟩
  memorySafety := by
    intro p a
    obtain ⟨z,h,_⟩ := a.run
    exact ⟨z,h,h.safe⟩
  termination := by
    intro p a
    obtain ⟨z,h,_⟩ := a.run
    exact ⟨z,h,h.bounded⟩
  concurrency := by
    intro p a
    obtain ⟨z,h,_⟩ := a.run
    exact ⟨z,h,h.safe,h.concurrent⟩
  publicTrace := by
    intro p a b same
    obtain ⟨u,v,one,two,eq,_⟩ := same.paired
    exact ⟨u,v,one,two,eq⟩
  disclosure := by
    intro p a b same
    obtain ⟨u,v,one,two,_,agreement⟩ := same.paired
    exact ⟨u,v,one,two,agreement⟩
  timing := by
    intro p a b cost same
    obtain ⟨u,v,one,two,eq,_⟩ := same.paired
    exact ⟨u,v,one,two,congrArg cost eq⟩
  effects := by
    intro p a
    obtain ⟨z,h,agreement⟩ := a.run
    exact ⟨z,h,agreement,h.no_os⟩

theorem equal : Discv5.Baseline.Equal requirements :=
  (And.intro equal_core _root_.RISCV64.discv5_record_build.equal).1

end RISCV64.discv5_record_change
