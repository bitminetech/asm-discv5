import ImportedProofs.Secp256k1Sign.RecordChangeSignedNativeRISCV64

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

variable {t w : CPU} {sk : Vector UInt8 32} {live keep : Address → Prop}
    {event : EntrySet.Entry} {b : Bucket.RISCV64.Placement} {m n k out : RegisterMachine}

variable {u z v : CPU} {more also : Address → Prop}
    {a b : NestedBuild l layout p (Change.next x req.writes)}

open Crypto.Baseline (BorrowScope)
variable {r : Runtime layout p.ordinary} {scope : BorrowScope}

def FailureRun (r : Runtime layout p.ordinary) (tick : Nat) (m n : RegisterMachine) (s : CPU) :=
  ∃ k u, r.localRun tick m s .status k ∧
    r.localRun (tick + Segment.status.code.length) k (checked s) .decrement u ∧
    InvokeRun r (tick + Segment.status.code.length + Segment.decrement.code.length)
      u (unbuild s) .restore .restore n

def SuccessRun (r : Runtime layout p.ordinary) (tick : Nat) (m n : RegisterMachine) (s : CPU) :=
  ∃ k, r.localRun tick m s .status k ∧
    InvokeRun r (tick + Segment.status.code.length) k (checked s) .emit .emit n

theorem Running.status_native {q : CPU} (cpu : Running r m q) (tick : Nat)
    (pc : q.pc = r.initial.pc + 118) (root : q.reg 18 = rootPtr r.initial)
    (rights : CounterAccess r)
    (status : (route x req sk = .published ∧ q.reg 10#5 = 0#64) ∨
      (route x req sk = .failed ∧ q.reg 10#5 ≠ 0#64)) :
    (route x req sk = .published ∧ ∃ n, SuccessRun r tick m n q ∧
      Running r n (toEmit r.initial.pc (checked q))) ∨
    (route x req sk = .failed ∧ ∃ n, FailureRun r tick m n q ∧
      Running r n (toRestore r.initial.pc (unbuild q))) := by
  obtain ⟨k,test,after⟩ := cpu.block tick .status pc (by simp [Segment.operands])
  have branch : Running r k (checked q) := after
  have check := status_effect q true r.initial.pc pc
  rcases status with ⟨yes,ok⟩|⟨no,bad⟩
  · have ip : (checked q).pc = r.initial.pc + 120 := by
      rw [checked,check,if_pos ok,if_pos rfl]
    obtain ⟨n,path,endState⟩ := branch.emit_native (tick + Segment.status.code.length) ip
    exact .inl ⟨yes,n,⟨k,test,path⟩,endState⟩
  · have ip : (checked q).pc = r.initial.pc + 128 := by
      rw [checked,check,if_neg bad,if_pos rfl]
    have state : (checked q).reg 18 = rootPtr r.initial := by
      rw [checked,check]
      exact root
    obtain ⟨u,path,dec,pos⟩ := branch.count (tick + Segment.status.code.length) false ip state rights
    obtain ⟨n,steps,done⟩ := dec.restore_native
      (tick + Segment.status.code.length + Segment.decrement.code.length) pos
    exact .inr ⟨no,n,⟨k,u,test,path,steps⟩,done⟩

theorem AtBuild.continue_native {e : a.Environment} {tick y last tr}
    (h : AtBuild r.initial t w x req a live keep)
    (run : SignedRun r.initial w x req a capacity used e tick y last tr)
    (cpu : Running r last (RecordBuild.RISCV64.exitState y))
    (rights : CounterAccess r) :
    let q := RecordBuild.RISCV64.exitState y
    let nextTick := tick + budget l (Change.next x req.writes)
    (route x req a.key = .published ∧ ∃ n, SuccessRun r nextTick last n q ∧
      Running r n (publishCall r.initial.pc y)) ∨
    (route x req a.key = .failed ∧ ∃ n, FailureRun r nextTick last n q ∧
      Running r n (toRestore r.initial.pc (unbuild q))) := by
  exact cpu.status_native _ run.pc (run.root.trans h.reach.root) rights
    (Resume.branch (req := req) run.resumed h.prepared.ordered h.prepared.valid h.reach.data.room run.status)

def ExitAccess (r : Runtime layout p.ordinary) :=
  ∀ slot ∈ savedRegs, ReadAccess r (frameSP r.initial + BitVec.ofNat 64 (slot.2 * 8))

theorem Running.finish_native (cpu : Running r m v)
    (tick : Nat) (post : SafeExit r.initial v) (rights : ExitAccess r) :
    ∃ out, r.localRun tick m v .exit out ∧ Running r out (returnedState v) := by
  have pc : v.pc = r.initial.pc + 152 := post.last.pc
  have stack : v.reg 2 = frameSP r.initial := post.last.inputs
  apply cpu.block tick .exit pc
  intro ev seen
  simp only [Segment.operands,List.mem_map] at seen
  obtain ⟨⟨reg,i⟩,member,rfl⟩ := seen
  rw [stack]
  exact cpu.read _ (rights _ member).1 (rights _ member).2

theorem Running.done_native (cpu : Running r m v)
    (tick : Nat) (pc : v.pc = r.initial.pc + 126)
    (post : SafeExit r.initial (skipRestore v)) (rights : ExitAccess r) :
    ∃ k out, r.localRun tick m v .done k ∧
      r.localRun (tick + Segment.done.code.length) k (skipRestore v) .exit out ∧
      Running r out (returnedState (skipRestore v)) := by
  obtain ⟨k,steps,after⟩ := cpu.block tick .done pc (by simp [Segment.operands])
  have atExit : Running r k (skipRestore v) := after
  obtain ⟨out,ran,done⟩ := atExit.finish_native (tick + Segment.done.code.length) post rights
  exact ⟨k,out,steps,ran,done⟩

end Discv5.RecordChange.RISCV64
