import Proofs.Discv5ShellReceiveMacOSX86LazyHelper

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellClose.X86_64.MacOS (ripJump)
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (read_word_unchanged writeN_outside)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

namespace Binding

variable {base binder : Val} {i : Image UInt8} {u v w : Cpu} {m n : Mem}

structure FirstUse (base binder : Val) (i : Image UInt8) (s : Cpu) : Prop where
  mapping : Mapping base binder i s.mem
  live : s.ms = none
  pc : s.rip = rebaseAddress base i.trampoline
  pending : s.mem.readSize .q (rebaseAddress base i.pointerSlot) = rebaseAddress base i.helper
  target : canonical (rebaseAddress base i.helper) = true
  index : Separate base i (s.regs.rsp-8)
  cookie : Separate base i (s.regs.rsp-16)

def boundState (base api : Val) (i : Image UInt8) (s : Cpu) :=
  {s with
    rip := api
    regs := {s.regs with r11 := rebaseAddress base intelCookie}
    mem := resolveSlot base api i (lazyStack base i s)}

def Resolve (base binder api : Val) (i : Image UInt8) (s : Cpu) (tr : List Access) (t : Cpu) :=
  ∃ w, ImportedExec base i s tr w ∧ w.ms = none ∧ BinderEntry base binder i w ∧
    t = binderReturn base api i w

def trampolineTrace (base : Val) (i : Image UInt8) : Access :=
  ⟨rebaseAddress base i.trampoline,6,some (rebaseAddress base i.pointerSlot,8),none⟩

theorem trampoline_access (pc : u.rip = rebaseAddress base i.trampoline) :
    observe u (ripJump (i.pointerSlot - (i.trampoline + 6))) = trampolineTrace base i := by
  rw [jump_access,pc,rebase_displacement]
  rfl

def firstTrace (base sp : Val) (i : Image UInt8) : List Access :=
  trampolineTrace base i :: helperTrace base (rebaseAddress base i.helper) sp

theorem first_use (h : FirstUse base binder i u) (api : Val) :
    Resolve base binder api i u (firstTrace base u.regs.rsp i) (boundState base api i u) ∧
      (firstTrace base u.regs.rsp i).length = 6 ∧
      (boundState base api i u).mem.readSize .q (rebaseAddress base i.pointerSlot) = api := by
  let s := u.setRip (rebaseAddress base i.helper)
  have branch := imported_stub base _ i u h.live h.pc h.pending h.target
  obtain ⟨run,live,entry,effect⟩ :=
    helper_steps (s := s) h.mapping h.live rfl h.index h.cookie
  have first : (i.trampoline,i.trampolineCode,ripJump (i.pointerSlot-(i.trampoline+6))) ∈
      importCode i := List.mem_cons_self ..
  have path := retire_cons h.mapping first h.live h.pc branch (trampoline_access h.pc) run
  have eq : boundState base api i u = binderReturn base api i (endHelper i s) := by
    rw [effect]
    simp [binderReturn,boundState,staged,s,Cpu.setRip,lazyStack,BitVec.sub_add_cancel]
  exact ⟨⟨_,path,live,entry,eq⟩,rfl,Discv5.Bucket.X86_64.read_write_word _ _ _⟩

def Outside (base : Val) (i : Image UInt8) (s : Cpu) (z : Val) :=
  (∀ j < 8, z ≠ rebaseAddress base i.pointerSlot + BitVec.ofNat 64 j) ∧
  (∀ j < 8, z ≠ s.regs.rsp-16 + BitVec.ofNat 64 j) ∧
  (∀ j < 8, z ≠ s.regs.rsp-8 + BitVec.ofNat 64 j)

theorem bound_outside (api : Val) {z : Val} (h : Outside base i u z) :
    (boundState base api i u).mem.read z = u.mem.read z :=
  (writeN_outside _ _ _ api 8 h.1).trans
    ((writeN_outside _ _ _ (rebaseAddress base intelCookie) 8 h.2.1).trans
      (writeN_outside _ _ _ (BitVec.ofNat 64 i.bindIndex) 8 h.2.2))

theorem bound_read (api : Val) (p : Val) (h : ∀ j < 8, Outside base i u (p+BitVec.ofNat 64 j)) :
    (boundState base api i u).mem.readSize .q p = u.mem.readSize .q p :=
  read_word_unchanged _ fun j hj => bound_outside api (h j hj)

end Binding

end Discv5.ShellReceive.MacOS.X86_64
