import Requirements.Discv5OnWhoareyouRISCV64
import Equal.Discv5DeriveKeysRISCV64
import Equal.Discv5IDSignRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerWrite NativeEffects)
open Discv5.RecordChange.RISCV64 (WrapperReturnABI)
set_option maxRecDepth 54000
set_option maxHeartbeats 5500000
attribute [local irreducible] PacketEncode.reference IDSign.reference publicKey

variable {p : Parameters} {a b : Invocation p} {u v : Journey}

theorem Ran.agrees (h : Ran a u) : Agrees a u :=
  (a.resources.finished h).correct

theorem Ran.returns (h : Ran a u) : Returns a u :=
  (a.resources.finished h).abi

theorem Invocation.run (a : Invocation p) : ∃ z, Ran a z ∧ Agrees a z := by
  obtain ⟨z,h⟩ := a.resources.run a.schedule
  exact ⟨z,h,Ran.agrees h⟩

theorem SamePublic.paired (h : SamePublic a b) :
    ∃ u v, Ran a u ∧ Ran b v ∧ trace a u = trace b v ∧
      Agrees a u ∧ Agrees b v ∧ Released a b u v := by
  obtain ⟨u,v,one,two,eq,released⟩ :=
    a.resources.pair b.resources a.schedule b.schedule h.inputs h.common
  exact ⟨u,v,one,two,eq,Ran.agrees one,Ran.agrees two,released⟩

theorem Ran.safe (h : Ran a u) : Safe a u :=
  ⟨Performed.fetches h,Performed.safe h,
    Performed.inside h⟩

theorem Ran.bounded (h : Ran a u) : Bounded a u := Performed.bounded h

theorem Ran.concurrent (h : Ran a u) : Concurrent a u :=
  fun peer e hit => IDVerify.RISCV64.observation_disjoint (Performed.inside h e hit) peer

theorem Ran.no_os (h : Ran a u) : NoOS a u :=
  a.resources.effects h

end Discv5.OnWhoareyou.RISCV64

namespace RISCV64.discv5_on_whoareyou

open Discv5.OnWhoareyou.RISCV64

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
  (And.intro equal_core (And.intro _root_.RISCV64.discv5_derive_keys.equal _root_.RISCV64.discv5_id_sign.equal)).1

end RISCV64.discv5_on_whoareyou
