import Requirements.Discv5OnWhoareyouX86_64
import Equal.Discv5DeriveKeysX86_64
import Equal.Discv5IDSignX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (byteView)
open Discv5.RecordBuild.X86_64 (reported)
open Discv5.Baseline (Address)
open Crypto.Baseline (BorrowScope DataRace EnvironmentAccess)
set_option maxRecDepth 54000
set_option maxHeartbeats 5500000
attribute [local irreducible] PacketEncode.reference IDSign.reference publicKey

variable {p : Parameters} {a b : Invocation p} {u v : Journey}

theorem Ran.agrees (h : Ran a u) : Agrees a u :=
  (Performed.finished h).correct

theorem Ran.returns (h : Ran a u) : Returns a u :=
  (Performed.finished h).abi

theorem Invocation.run (a : Invocation p) : ∃ z, Ran a z ∧ Agrees a z := by
  obtain ⟨z,h⟩ := a.resources.run a.schedule
  exact ⟨z,h,Ran.agrees h⟩

theorem SamePublic.paired (h : SamePublic a b) :
    ∃ u v, Ran a u ∧ Ran b v ∧ trace a u = trace b v ∧
      Agrees a u ∧ Agrees b v ∧ Released a b u v := by
  obtain ⟨u,v,one,two,eq,released⟩ :=
    a.resources.pair b.resources a.schedule b.schedule h.inputs h.pc h.sp
  exact ⟨u,v,one,two,eq,Ran.agrees one,Ran.agrees two,released⟩

theorem Ran.safe (h : Ran a u) : Safe a u :=
  ⟨Performed.fetches h a.resources a.text a.loan a.image,Performed.safe h,
    Performed.protected h a.resources a.rights⟩

theorem Ran.bounded (h : Ran a u) : Bounded a u := Performed.bounded h

theorem Ran.concurrent (h : Ran a u) : Concurrent a u :=
  (Performed.protected h a.resources a.rights).races

theorem Ran.no_os (h : Ran a u) : NoOS a u :=
  (Performed.protected h a.resources a.rights).effects

end Discv5.OnWhoareyou.X86_64

namespace X86_64.discv5_on_whoareyou

open Discv5.OnWhoareyou.X86_64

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
  (And.intro equal_core (And.intro _root_.X86_64.discv5_derive_keys.equal _root_.X86_64.discv5_id_sign.equal)).1

end X86_64.discv5_on_whoareyou
