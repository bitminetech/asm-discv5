import ImportedProofs.Secp256k1Sign.DatagramChildPairRISCV64

namespace Discv5.OnDatagram.RISCV64

set_option maxHeartbeats 5400000
set_option maxRecDepth 52000

variable {b : Buffers} {i : Input} {d : Delivery} {p : Bucket.RISCV64.Placement} {initial v : LogDistance.RISCV64.Machine}
  {u : Service b i d p initial} {tr : ChildTrace}

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerPlatform)
open Discv5.RecordChange.RISCV64 (exitState WrapperReturnABI)

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {r : Runtime layout ordinary}
  {s : CPU} {tick : Nat}

structure ServiceAccess (r : Runtime layout ordinary) (s : CPU) (u : Service b i d p initial) : Prop where
  borrow : u.borrow r
  host : ∀ tr v, ChildRun u tr v → u.host r v
  access : ∀ tr v, ChildRun u tr v →
    SafeOperands (rejoin d.destination (u.exitCPU layout s v tr)) .exit
  even : r.initial.reg 1 &&& ~~~(1#64) = r.initial.reg 1

structure Station (r : Runtime layout ordinary) (s : CPU) (u : Service b i d p initial) : Prop where
  site : Entered r.link r.initial.pc (frameSP r.initial) b i d p initial
  frame : ParentFrame r initial s
  rights : ServiceAccess r s u

noncomputable def finishAt (layout : TranslatedMemory) (s : CPU)
    (u : Service b i d p initial) (tr : ChildTrace) (v : RegisterMachine) :=
  exitState (rejoin d.destination (u.exitCPU layout s v tr))

structure CompletedService (r : Runtime layout ordinary) (s : CPU) (u : Service b i d p initial)
    (tick : Nat) (tr : ChildTrace) (v out : RegisterMachine) : Prop where
  run : ChildRun u tr v
  report : ChildReport u tr v
  tail : Resumed r d.destination v (u.exitCPU layout s v tr)
  native : let cpu := u.exitCPU layout s v tr
    ∃ n, r.returnPath tick v cpu n d.destination ∧
      r.localRun (r.exitTick tick d.destination) n (rejoin d.destination cpu) .exit out
  final : ∃ m, ∃ platform : PeerPlatform layout ordinary m r.initial,
    Running {r with entered := m, platform := platform} out (finishAt layout s u tr v)
  abi : WrapperReturnABI r.initial (finishAt layout s u tr v)
  memory : (finishAt layout s u tr v).mem = (u.exitCPU layout s v tr).mem

theorem Station.close (a : Station r s u) (run : ChildRun u tr v) (tick : Nat) :
    ∃ out, CompletedService r s u tick tr v out := by
  have report := run.report a.site.data
  have perm := a.rights
  have tail := report.tail a.site a.frame perm.borrow (perm.host _ _ run) (perm.access _ _ run)
  obtain ⟨m,platform,ready⟩ := tail
  obtain ⟨n,out,path,exit,done,abi,mem⟩ := ready.close tick perm.even
  exact ⟨out,run,report,⟨m,platform,ready⟩,⟨n,path,exit⟩,⟨m,platform,done⟩,abi,mem⟩

theorem Station.complete (a : Station r s u) (tick : Nat) :
    ∃ tr v out, CompletedService r s u tick tr v out := by
  obtain ⟨_,_,run⟩ := u.run a.site.data
  exact ⟨_,_,a.close run tick⟩

theorem Station.pair {other : RegisterMachine} {t : CPU} {j : Input} {e : Delivery}
    {r' : Runtime layout ordinary} {w : Service b j e p other} (a : Station r s u) (c : Station r' t w)
    (same : PublicTasks u.task w.task) (pc : r.initial.pc = r'.initial.pc)
    (sp : frameSP r.initial = frameSP r'.initial) (link : r.link = r'.link) (leftTick rightTick : Nat) :
    ∃ es fs y z out out', CompletedService r s u leftTick es y out ∧
      CompletedService r' t w rightTick fs z out' ∧
      ChildPair u.task w.task es fs y z ∧ d.destination = e.destination ∧
      tailEvents r.link d.destination (u.exitCPU layout s y es) =
        tailEvents r'.link e.destination (w.exitCPU layout t z fs) := by
  obtain ⟨es,fs,y,z,one,two,paired,eq⟩ := Service.pair same a.site.data c.site.data
  obtain ⟨out,left⟩ := a.close one leftTick
  obtain ⟨out',right⟩ := c.close two rightTick
  refine ⟨es,fs,y,z,out,out',left,right,paired,eq,?_⟩
  obtain ⟨_,_,first⟩ := left.tail
  obtain ⟨_,_,last⟩ := right.tail
  rw [← eq,← link]
  rw [← eq] at last
  exact first.public last pc sp r.link

end Discv5.OnDatagram.RISCV64
