import ImportedProofs.Secp256k1Sign.DatagramChildPairX86_64

namespace Discv5.OnDatagram.X86_64

set_option maxHeartbeats 5400000
set_option maxRecDepth 52000

variable {b : Buffers} {i : Input} {d : Delivery} {initial v : X86.Cpu}
  {u : Service b i d initial} {tr : ChildTrace}

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.IDVerify.X86_64.CallerABI (returnPC Returned)
attribute [local irreducible] execute

variable {l : LinkLayout} {s : X86.Cpu} {A : Authority}

/-- The outer stack and text belong to the wrapper throughout the
    selected service. Resume permissions concern only its own epilogue. -/
structure ServiceAccess (A : Authority) (l : LinkLayout) (s : X86.Cpu) (u : Service b i d initial) : Prop where
  borrow : u.borrow l s
  access : ∀ tr v, ChildRun u tr v → ExitAccess A l s d.destination v
  live : s.ms = none
  back : canonical (returnPC s) = true
  sep : ∀ q, A.executable q → ¬A.writable q

structure Station (A : Authority) (l : LinkLayout) (s : X86.Cpu) (u : Service b i d initial) : Prop where
  site : Entered l s.rip (s.regs.rsp-56) b i d initial
  frame : ParentFrame A l s initial
  rights : ServiceAccess A l s u

def finishAt (l : LinkLayout) (h : Handler) (v : X86.Cpu) :=
  execute (block l .exit) (rejoin l h v)

structure CompletedService (A : Authority) (l : LinkLayout) (s : X86.Cpu) (u : Service b i d initial)
    (tr : ChildTrace) (v : X86.Cpu) : Prop where
  run : ChildRun u tr v
  report : ChildReport u tr v
  tail : Tail A l s d.destination v
  path : ReturnPath A l v d.destination
  exit : LocalRun A l .exit (rejoin l d.destination v)
  abi : Returned s (rejoin l d.destination v) (finishAt l d.destination v)
  memory : (finishAt l d.destination v).mem = v.mem

theorem Station.close (a : Station A l s u) (run : ChildRun u tr v) :
    CompletedService A l s u tr v := by
  have report := run.report a.site.data
  have perm := a.rights
  have tail := report.tail a.site a.frame perm.borrow (perm.access _ _ run)
  obtain ⟨path,exit,abi,mem⟩ := tail.close perm.live perm.back perm.sep
  exact ⟨run,report,tail,path,exit,abi,mem⟩

theorem Station.complete (a : Station A l s u) : ∃ tr v, CompletedService A l s u tr v := by
  obtain ⟨_,_,run⟩ := u.run a.site.data
  exact ⟨_,_,a.close run⟩

theorem Station.pair {other t : X86.Cpu} {j : Input} {e : Delivery} {B : Authority}
    {w : Service b j e other} (a : Station A l s u) (c : Station B l t w)
    (same : PublicTasks u.task w.task) (pc : s.rip = t.rip)
    (sp : s.regs.rsp = t.regs.rsp) :
    ∃ es fs y z, CompletedService A l s u es y ∧ CompletedService B l t w fs z ∧
      ChildPair u.task w.task es fs y z ∧ d.destination = e.destination ∧
      tailEvents l d.destination y = tailEvents l e.destination z := by
  obtain ⟨es,fs,y,z,one,two,paired,eq⟩ := Service.pair same a.site.data c.site.data
  have left := a.close one
  have right := c.close two
  refine ⟨es,fs,y,z,left,right,paired,eq,?_⟩
  rw [← eq]
  exact left.tail.public (eq.symm ▸ right.tail) pc sp

end Discv5.OnDatagram.X86_64
