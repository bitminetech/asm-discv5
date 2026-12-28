import Requirements.Discv5RecordChangeX86_64
import Equal.Discv5RecordBuildX86_64

namespace Discv5.RecordChange.X86_64

open Discv5.Baseline (Address)
open Discv5.RecordBuild
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.X86_64
open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)
open X86
open Crypto.X86_64 (byteView)
open Discv5.IDSign.X86_64 (decodeChunk)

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
  obtain ⟨f,g,first,second,calls,left,right⟩ :=
    a.ticket.transactions b.ticket same release a.setter b.setter
  obtain ⟨seen,output⟩ := left.1.public right.1 same back a.ticket.val b.ticket.val release
  refine ⟨⟨f,first,calls⟩,⟨g,second,calls⟩,left,right,?_,left.1.effect,right.1.effect,output⟩
  exact congrArg₂ Prod.mk (congrArg (path p.request.endpoint) release.route_eq)
    (congrArg (fun events => (events,calls)) seen)

theorem Invocation.run (a : Invocation p) : ∃ z, Ran a z ∧ Agrees a z := by
  obtain ⟨z,_,run,_,_,agreement,_⟩ := (Public.refl a).paired
  exact ⟨z,run,agreement⟩

theorem Ran.returns (h : Ran a u) : Returns a u := h.1.exit

theorem Ran.fetches (h : Ran a u) : Fetches a u := by
  have valid := Transaction.loaded a.text a.setter h
  intro edge member j op mem
  have installed : Installed a.ticket.provision.exec a.cpu.rip (u.states.atBlock edge) :=
    all_positions valid edge member
  rw [a.executable] at installed
  exact installed.fetch edge mem

theorem Ran.safe (h : Ran a u) : Safe a u :=
  ⟨h.fetches,Transaction.safe h,h.1.accessible a.grants,h.1.protected a.rights⟩

theorem Ran.bounded (h : Ran a u) : Bounded a u := Transaction.bound h

theorem Ran.concurrent (h : Ran a u) : Concurrent a u := (h.1.protected a.rights).races

theorem Ran.no_os (h : Ran a u) : NoOS a u := (h.1.protected a.rights).effects

end Discv5.RecordChange.X86_64

namespace X86_64.discv5_record_change

open Discv5.RecordChange.X86_64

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
  (And.intro equal_core _root_.X86_64.discv5_record_build.equal).1

end X86_64.discv5_record_change
