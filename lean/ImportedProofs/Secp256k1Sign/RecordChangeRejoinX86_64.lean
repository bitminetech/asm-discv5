import ImportedProofs.Secp256k1Sign.RecordChangeDockX86_64

namespace Discv5.RecordChange.X86_64

open Discv5.RecordBuild
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.X86_64
open Discv5.Baseline (Address)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] RecordBuild.reference RecordBuild.signature Change.wire

variable {l : LinkLayout} {base : Address} {x : Input} {req : Request}
    {capacity used : Nat} {before saved : StateBytes}

open Crypto.Baseline (AccessEvent)
variable {parent : Address} {s : Cpu}

structure Rejoined (parent : Address) (s : Cpu)
    (a : NestedBuild l base (Change.next x req.writes))
    (before saved : StateBytes) (capacity used : Nat) (e : a.Environment) (tick : Nat)
    (v : Cpu) (tr : Report) (xs : List AccessEvent) : Prop where
  scheduled : a.Scheduled e tick v tr xs
  effect : Allowed a.scope xs
  pc : (execute leave v).rip = parent + 113
  stack : (execute leave v).regs.rsp = s.regs.rsp
  root : (execute leave v).regs.rbp = s.regs.rbp
  backup : (execute leave v).regs.r12 = s.regs.r12
  scratch : (execute leave v).regs.r15 = s.regs.r15
  platform : (execute leave v).ms = none ∧
    Crypto.X86_64.SHA.stablePlatform (execute leave v) = Crypto.X86_64.SHA.stablePlatform a.cpu
  status : (execute leave v).regs.rax = BitVec.ofNat 64 (RecordBuild.reference (Change.next x req.writes) a.key).1
  frame : ∀ q, a.scope.protected q → ¬footprint (statePtr a.cpu) (workPtr a.cpu) q →
    (byteView (execute leave v).mem).cells q = (byteView a.cpu.mem).cells q
  bound : tr.steps ≤ budget l a.cpu (Change.next x req.writes)
  resumed : Resume before saved x req.writes a.key capacity used
    (stateAt (byteView (execute leave v).mem) ((execute leave v).regs.rbp)) ((execute leave v).regs.rax)

theorem Dock.rejoin {a : NestedBuild l base (Change.next x req.writes)} {e : a.Environment}
    {tick v tr xs} (d : Dock parent s a.cpu)
    (run : a.Scheduled e tick v tr xs) (eff : Allowed a.scope xs)
    (post : Resumed (req := req) a v before saved capacity used) :
    Rejoined (req := req) parent s a before saved capacity used e tick v tr xs := by
  obtain ⟨ts,fields,more,obs,h,eq,_⟩ := run.1
  obtain ⟨pub,⟨abi,platform⟩,frame,bound⟩ := h.guarantees a.loans.resources
  obtain ⟨pc,stack,root,tmp,scratch⟩ := d.returned abi
  refine ⟨run,eff,pc,stack,root,tmp,scratch,⟨abi.live,platform⟩,pub.1,frame,?_,?_⟩
  · rw [eq];exact bound
  · rw [root,← d.arg];exact post

theorem signing_pair {u : Cpu} {other copy : StateBytes}
    (a b : NestedBuild l base (Change.next x req.writes))
    (ea : a.Environment) (eb : b.Environment) (ta tb : Nat)
    (room : full x req.writes = false) (space : 328 ≤ capacity - 24 - used)
    (one : Journal (req := req) a before saved) (two : Journal (req := req) b other copy)
    (first : Dock parent s a.cpu) (second : Dock parent u b.cpu)
    (root : s.regs.rbp = u.regs.rbp) (stack : s.regs.rsp = u.regs.rsp)
    (release : RecordBuild.reference (Change.next x req.writes) a.key =
      RecordBuild.reference (Change.next x req.writes) b.key) :
    plan x req a.key = plan x req b.key ∧
    ∃ v w tr xs ys,
      Rejoined (req := req) parent s a before saved capacity used ea ta v tr xs ∧
      Rejoined (req := req) parent u b other copy capacity used eb tb w tr ys := by
  obtain ⟨path,v,w,tr,xs,ys,left,right,eff,eff',post,post'⟩ :=
    build_pair a b ea eb ta tb room space one two (first.public second root stack release)
  exact ⟨path,v,w,tr,xs,ys,first.rejoin left eff post,second.rejoin right eff' post'⟩

end Discv5.RecordChange.X86_64
