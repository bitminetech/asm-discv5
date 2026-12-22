import ImportedProofs.Secp256k1Sign.DatagramChildPairARM64

namespace Discv5.OnDatagram.ARM64

set_option maxHeartbeats 5400000
set_option maxRecDepth 52000

variable {b : Buffers} {i : Input} {d : Delivery} {initial v : Arm64.State}
  {u : Service b i d initial} {tr : ChildTrace}

open Arm64 Crypto.ARM64.Imported
open Discv5.Imported.Secp256k1LiftX.ARM64 (SaveAccess)
attribute [local irreducible] runDecoded

variable {l : LinkLayout} {s : Arm64.State}

/-- The outer stack and text belong to the wrapper throughout the
    selected service. Resume permissions concern only its own epilogue. -/
structure ServiceAccess (l : LinkLayout) (s : Arm64.State) (u : Service b i d initial) : Prop where
  borrow : u.borrow l s
  access : ∀ tr v, ChildRun u tr v → ExitAccess l s v
  save : SaveAccess s

structure Station (l : LinkLayout) (s : Arm64.State) (u : Service b i d initial) : Prop where
  site : Entered l s.pc (s.sp-96) b i d initial
  frame : ParentFrame l s initial
  rights : ServiceAccess l s u

def finishAt (l : LinkLayout) (h : Handler) (v : Arm64.State) :=
  runDecoded (block l .exit) (rejoin l h v)

structure CompletedService (l : LinkLayout) (s : Arm64.State) (u : Service b i d initial)
    (tr : ChildTrace) (v : Arm64.State) : Prop where
  run : ChildRun u tr v
  report : ChildReport u tr v
  tail : Tail l s d.destination v
  path : ReturnPath l s.pc v d.destination
  exit : LocalRun l s.pc .exit (rejoin l d.destination v)
  abi : RecordBuild.ARM64.Returned s (finishAt l d.destination v)
  memory : (finishAt l d.destination v).mem = v.mem

theorem Station.close (a : Station l s u) (run : ChildRun u tr v) :
    CompletedService l s u tr v := by
  have report := run.report a.site.data
  have perm := a.rights
  have tail := report.tail a.site a.frame perm.borrow (perm.access _ _ run)
  obtain ⟨path,exit,abi,mem⟩ := tail.close perm.save
  exact ⟨run,report,tail,path,exit,abi,mem⟩

theorem Station.complete (a : Station l s u) : ∃ tr v, CompletedService l s u tr v := by
  obtain ⟨_,_,run⟩ := u.run a.site.data
  exact ⟨_,_,a.close run⟩

theorem Station.pair {other t : Arm64.State} {j : Input} {e : Delivery}
    {w : Service b j e other} (a : Station l s u) (c : Station l t w)
    (same : PublicTasks u.task w.task) (pc : s.pc = t.pc)
    (sp : s.sp = t.sp) (back : s.readReg64 .lr = t.readReg64 .lr) :
    ∃ es fs y z, CompletedService l s u es y ∧ CompletedService l t w fs z ∧
      ChildPair u.task w.task es fs y z ∧ d.destination = e.destination ∧
      tailEvents l d.destination y = tailEvents l e.destination z := by
  obtain ⟨es,fs,y,z,one,two,paired,eq⟩ := Service.pair same a.site.data c.site.data
  have left := a.close one
  have right := c.close two
  refine ⟨es,fs,y,z,left,right,paired,eq,?_⟩
  rw [← eq]
  exact left.tail.public (eq.symm ▸ right.tail) pc sp back

end Discv5.OnDatagram.ARM64
