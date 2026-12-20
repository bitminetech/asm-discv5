import ImportedProofs.Secp256k1Sign.RecordChangeDockRISCV64

namespace Discv5.RecordChange.RISCV64

open Discv5.RecordBuild
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.RISCV64
open Discv5.Baseline (Address)
open LeanRV64D Crypto.RISCV64
open Discv5.Copy.RISCV64 (Placement)
open Discv5.Reseed.RISCV64 (TranslatedMemory)

set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] RecordBuild.reference RecordBuild.signature Change.wire

variable {l : LinkLayout} {layout : TranslatedMemory} {p : Placement} {x : Input} {req : Request}
    {capacity used : Nat} {before saved : StateBytes}

open Discv5.Reseed.RISCV64 (VirtualState NativeEffects)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Crypto.RISCV64.SailPort
variable {parent : Address} {s : CPU}

structure Rejoined (parent : Address) (s : CPU)
    (a : NestedBuild l layout p (Change.next x req.writes))
    (before saved : StateBytes) (capacity used : Nat) (e : a.Environment) (tick : Nat)
    (v : CPU) (out : RegisterMachine) (tr : List Access) : Prop where
  scheduled : a.Scheduled e tick v out tr
  effect : Covered layout tr
  pc : (exitState v).pc = parent + 118
  stack : (exitState v).reg 2 = s.reg 2
  root : (exitState v).reg 18 = s.reg 18
  backup : (exitState v).reg 19 = s.reg 19
  scratch : (exitState v).reg 26 = s.reg 26
  platform : VirtualState layout out (exitState v) ∧ SystemRegistersAgree a.entered out ∧
    RAMFrame p.ordinary a.entered out ∧ NativeEffects a.entered out
  status : (exitState v).reg 10 = BitVec.ofNat 64 (RecordBuild.reference (Change.next x req.writes) a.key).1
  frame : ∀ q, a.scope.protected q → ¬footprint (statePtr a.cpu) (workPtr a.cpu) q →
    (exitState v).mem.cells q = a.cpu.mem.cells q
  bound : ∃ j last, ReturnPath layout p l a.cpu a.entered (Change.next x req.writes) a.key e.peers j v last out ∧
    j + (exitBlock l).length ≤ tick + budget l (Change.next x req.writes)
  resumed : Resume before saved x req.writes a.key capacity used
    (stateAt (exitState v).mem ((exitState v).reg 18)) ((exitState v).reg 10)

theorem Dock.rejoin {a : NestedBuild l layout p (Change.next x req.writes)} {e : a.Environment}
    {tick v out tr} (d : Dock parent s a.cpu)
    (run : a.Scheduled e tick v out tr) (eff : Covered layout tr)
    (post : Resumed (req := req) a v before saved capacity used) :
    Rejoined (req := req) parent s a before saved capacity used e tick v out tr := by
  obtain ⟨ts,fields,more,obs,h,eq,_⟩ := run.1
  obtain ⟨pub,⟨view,abi,platform⟩,frame,bound⟩ := h.guarantees (a.entry e)
  obtain ⟨pc,stack,root,tmp,scratch⟩ := d.returned abi
  refine ⟨run,eff,pc,stack,root,tmp,scratch,⟨view,platform⟩,pub.1,frame,bound,?_⟩
  · rw [root,← d.arg];exact post

theorem signing_pair {u : CPU} {other copy : StateBytes}
    (a b : NestedBuild l layout p (Change.next x req.writes))
    (ea : a.Environment) (eb : b.Environment) (ta tb : Nat)
    (room : full x req.writes = false) (space : 328 ≤ capacity - 24 - used)
    (one : Journal (req := req) a before saved) (two : Journal (req := req) b other copy)
    (first : Dock parent s a.cpu) (second : Dock parent u b.cpu)
    (root : s.reg 18 = u.reg 18) (stack : s.reg 2 = u.reg 2)
    (release : RecordBuild.reference (Change.next x req.writes) a.key =
      RecordBuild.reference (Change.next x req.writes) b.key) :
    plan x req a.key = plan x req b.key ∧
    ∃ v w out last trace,
      Rejoined (req := req) parent s a before saved capacity used ea ta v out trace ∧
      Rejoined (req := req) parent u b other copy capacity used eb tb w last trace := by
  obtain ⟨path,v,w,out,last,tr,left,right,eff,post,post'⟩ :=
    build_pair a b ea eb ta tb room space one two (first.public second root stack release)
  exact ⟨path,v,w,out,last,tr,first.rejoin left eff post,second.rejoin right eff post'⟩

end Discv5.RecordChange.RISCV64
