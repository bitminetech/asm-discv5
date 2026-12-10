import Proofs.Discv5ShellCloseX86_64MacOSRetire
import Proofs.Discv5ShellCloseX86_64MacOSFrame

namespace Discv5.ShellClose.X86_64.MacOS

open X86 Discv5.Baseline
open Discv5.ShellClose.Linux (Socket DescriptorTable)
open Discv5.ShellClose.MacOS (Completion)
open Discv5.ShellClose.X86_64.Linux (zero_effect zeroStatus)
open Discv5.Bucket.X86_64 (spillAddress spillRegister spill_one_less immediate_add return_effect)

set_option maxRecDepth 5500
set_option maxHeartbeats 3500000

def undoAlign (u : Cpu) : Cpu :=
  {u with
    regs := {u.regs with rsp := u.regs.rsp + 8}
    flags := Flags.add .q u.regs.rsp 8 u.flags
    rip := u.rip + 4}

def finalReturn (s u : Cpu) : Cpu :=
  let popped := popState (undoAlign (zeroStatus u)) 6
  {popped with
    regs := {popped.regs with rsp := s.regs.rsp + 8}
    rip := continuation s}

def tailTrace (u : Cpu) : List Observation :=
  let v := undoAlign (zeroStatus u)
  [observe u (wrap 14).opcode, observe (zeroStatus u) (wrap 15).opcode] ++
  popTrace v 6 ++ [observe (popState v 6) (wrap 22).opcode]

theorem undo_effect (u : Cpu) (live : u.ms = none) :
    step (wrap 15).opcode u = undoAlign u := by
  change step ⟨.bin .add .q (.reg .rsp) (.imm 8),4⟩ u = _
  rw [immediate_add u .rsp 8 4 live]
  rfl

theorem zeroFacts (u : Cpu) :
    (zeroStatus u).ms = u.ms ∧ (zeroStatus u).mem = u.mem ∧
      (zeroStatus u).regs.rsp = u.regs.rsp ∧ (zeroStatus u).rip = u.rip + 2 ∧
      (zeroStatus u).regs.rax = 0 := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem executeTail {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {regs : Registers} {c : Completion} {s u : Cpu}
    (entry : Entry g loader owned table s) (live : u.ms = none)
    (writes : Writes (allowedWrite s) s.mem u.mem)
    (pc : u.rip = resume s.rip) (sp : u.regs.rsp = spillAddress s 7) :
    Returned s.rip (continuation s) loader regs c u (tailTrace u) (finalReturn s u) := by
  let z := zeroStatus u
  let v := undoAlign z
  have zf := zeroFacts u
  have zl : z.ms = none := zf.1.trans live
  have zm : z.mem = u.mem := zf.2.1
  have vpc : v.rip = (wrap 16).address s.rip := by
    change z.rip + 4 = s.rip + 46
    rw [zf.2.2.2.1, pc]
    change s.rip + 40 + 2 + 4 = _
    simp only [BitVec.add_assoc]
    rfl
  have vsp : v.regs.rsp = spillAddress s 6 := by
    change z.regs.rsp + 8#64 = _
    rw [zf.2.2.1, sp, ← show spillAddress s 6 - 8#64 = spillAddress s 7 from spill_one_less _ _,
      BitVec.sub_add_cancel]
  have zpc : z.rip = (wrap 15).address s.rip := by
    rw [zf.2.2.2.1, pc]
    change s.rip + 40 + 2 = s.rip + 42
    rw [BitVec.add_assoc]
    rfl
  have vm : v.mem = u.mem := zm
  have vs : Stable s v.mem := vm.symm ▸ stable_all entry writes
  have a := executeSite (regs := regs) (c := c) entry (wrap 14) live (stable_all entry writes) pc (zero_effect u live)
  have b := executeSite (regs := regs) (c := c) (u := z) entry (wrap 15) zl
    (zm.symm ▸ stable_all entry writes) zpc (undo_effect z zl)
  have d := pop_replay (regs := regs) (c := c) entry vpc vsp zl vs 6 (by decide)
  let w := popState v 6
  have wf := pop_properties s v vpc vsp zl 6 (by decide)
  have wm : w.mem = u.mem := wf.2.1.trans vm
  have wsp : w.regs.rsp = s.regs.rsp := by
    have h := wf.2.2.1
    change w.regs.rsp = s.regs.rsp - 0#64 at h
    simpa only [BitVec.sub_zero] using h
  have ret : Discv5.Bucket.X86_64.continuation w = continuation s := by
    change w.mem.readSize .q w.regs.rsp = continuation s
    rw [wm, wsp]
    exact layout_read_word entry writes 6 (Or.inl rfl)
  have target : canonical (Discv5.Bucket.X86_64.continuation w) = true := by
    rw [ret]
    exact (entry.executableReturns _ (by simp)).1
  have effect : step (wrap 22).opcode w = finalReturn s u := by
    change step ⟨.ret,1⟩ w = _
    rw [return_effect w wf.1 target, ret, wsp]
    rfl
  have final := executeSite (regs := regs) (c := c) (u := w) entry (wrap 22) wf.1
    (wm.symm ▸ stable_all entry writes) wf.2.2.2 effect
  refine ⟨?_,rfl⟩
  change Prefix s.rip (continuation s) loader regs c u
    (([observe u (wrap 14).opcode, observe z (wrap 15).opcode] ++ popTrace v 6) ++ _) _
  rw [List.append_assoc]
  exact a.append (b.append (d.append final))

end Discv5.ShellClose.X86_64.MacOS
