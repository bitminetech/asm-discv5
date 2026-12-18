import Proofs.Discv5ShellOpenX86_64MacOSCookie

namespace Discv5.ShellOpen.X86_64.MacOS

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.MacOS
open Discv5.ShellReceive.X86_64.Linux (fetch)
open Discv5.ShellClose.X86_64.MacOS (ripJump)
open Discv5.Bucket.X86_64 (offset_in read_write_word writeN_outside read_word_unchanged)

set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

variable [host : Host] {g : Grants} {ep : UDPEndpoint} {s t u z : Cpu} {v : Surface} {c : Exchange}
  {flags : Clobbers} {i : Slot} {n : Nat} {log : List Receipt} {op : Operation}

def stubEnd (s t : Cpu) (op : Operation) := t.setRip (initialTarget s.rip op)
def preBinder (s t : Cpu) (op : Operation) := commonStart s (stubEnd s t op) op
def binding (s t : Cpu) (op : Operation) := (pushed s (preBinder s t op)).setRip host.resolver
def atApi (s t : Cpu) (flags : Clobbers) (op : Operation) :=
  if host.unresolved op then resolved s.rip flags op (binding s t op) else stubEnd s t op

def indexMem (s t : Cpu) (op : Operation) : Mem :=
  t.mem.writeSize .q (s.regs.rsp - 216) (indexWord op)

def binderMem (s t : Cpu) (op : Operation) : Mem :=
  (indexMem s t op).writeSize .q (s.regs.rsp - 224) (key s.rip)

theorem binding_mem (s t : Cpu) (op : Operation) : (binding s t op).mem = binderMem s t op := by
  simp only [binding, pushed, preBinder, commonStart, stubEnd, indexed, Cpu.setRip, binderMem, indexMem]

omit host in
theorem indexBack (s t : Cpu) (op : Operation) :
    (binderMem s t op).readSize .q (s.regs.rsp - 224 + 8) = indexWord op := by
  have pos : s.regs.rsp - 224 + 8 = s.regs.rsp - 216 := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.sub_eq_add_neg]; rfl
  have read : (indexMem s t op).readSize .q (s.regs.rsp - 224 + 8) = indexWord op := by
    rw [pos]; exact read_write_word _ _ _
  refine Eq.trans ?_ read
  apply read_word_unchanged
  intro i hi
  apply writeN_outside
  intro j hj eq
  rw [BitVec.add_assoc] at eq
  have same := congrArg BitVec.toNat ((BitVec.add_right_inj _).mp eq)
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at same
  change (8 + i % 2^64) % 2^64 = j % 2^64 at same
  change j < 8 at hj
  omega

theorem attached (s t : Cpu) (op : Operation) (live : t.ms = none) :
    Attached s.rip s.regs.rsp op (binding s t op) := by
  have stack : (binding s t op).regs.rsp = s.regs.rsp - 224 := by
    simp only [binding, Cpu.setRip, pushed]
  refine ⟨?_, by simp only [binding, Cpu.setRip], stack, ?_, ?_⟩
  · simp only [binding, pushed, withCookie, preBinder, commonStart, indexed, stubEnd, Cpu.setRip, live]
  · rw [binding_mem, stack]; exact read_write_word _ _ _
  · rw [binding_mem, stack]; exact indexBack _ _ _

theorem dispatchRun (e : Entry g ep s) (fr : Frame s t) (flags : Clobbers) (op : Operation)
    (live : t.ms = none) (pc : t.rip = stub s.rip op) (stack : t.regs.rsp = s.regs.rsp - 208)
    (slot : t.mem.readSize .q (pointer s.rip op) = initialTarget s.rip op) :
    Dispatch s.rip (continuation s) s.regs.rsp flags op t
      (dispatchTrace s.rip s.regs.rsp op) (atApi s t flags op) := by
  have first := stubRun e fr op live pc slot
  cases pending : host.unresolved op with
  | false =>
    simp only [atApi,dispatchTrace,pending,Bool.false_eq_true,if_false,List.append_nil]
    exact .bound pending first
  | true =>
    have start : (stubEnd s t op).rip = helper s.rip op := by
      simp [stubEnd, Cpu.setRip, initialTarget, pending]
    have mid := helperRun e (t := stubEnd s t op) (fun a h => fr a h) op live start stack
    have frm : Frame s (preBinder s t op) := by
      intro a h
      simp only [preBinder,commonStart,indexed,stubEnd,Cpu.setRip]
      exact (indexStore e t.mem (indexWord op) _ (fun hit => h (sysWrite hit))).trans (fr _ h)
    have last := binderRun e frm live rfl rfl
    have chain := (first.append mid).append last
    have result := Dispatch.lazy (flags := flags) pending chain (attached s t op live)
    simp only [atApi,dispatchTrace,pending,if_true]
    exact result

end Discv5.ShellOpen.X86_64.MacOS
