import Proofs.Discv5ShellReceiveMacOSImports
import Proofs.Discv5BucketX86_64Prologue
import X86.Theorems

namespace Discv5.ShellReceive.MacOS.X86_64
open X86
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellClose.X86_64.MacOS (ripJump)

def rebaseAddress (base linked : Val) : Val := base + (linked - intelLinkBase)

theorem rebase_displacement (base linked length target : Val) :
    rebaseAddress base linked + length + (target - (linked + length)) =
      rebaseAddress base target := by
  simp only [rebaseAddress, BitVec.sub_eq_add_neg, BitVec.neg_add]
  rw [← BitVec.add_assoc _ target _, BitVec.add_comm _ target]
  simp only [BitVec.add_assoc]
  rw [show linked + (-intelLinkBase + (length + (-linked + -length))) = -intelLinkBase by
    calc
      _ = linked + -linked + (length + -length) + -intelLinkBase := by ac_rfl
      _ = _ := by rw [BitVec.add_comm linked (-linked), BitVec.add_left_neg,
        BitVec.add_comm length (-length), BitVec.add_left_neg, BitVec.zero_add, BitVec.zero_add]]
  ac_rfl

theorem imported_jump (s : Cpu) (disp value : Val) (live : s.ms = none)
    (contents : s.mem.readSize .q (s.rip + 6 + disp) = value)
    (target : canonical value = true) :
    step (ripJump disp) s = s.setRip value := by
  simp [ripJump, step, Cpu.stopped, live, Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset]
  change s.setRipChecked (s.mem.readSize .q (s.rip + 6 + disp)) = s.setRip value
  rw [contents]
  simp [Cpu.setRipChecked, Cpu.setRip, target]

theorem imported_stub (base destination : Val) (i : Image UInt8) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = rebaseAddress base i.trampoline)
    (contents : s.mem.readSize .q (rebaseAddress base i.lazyPointer) = destination)
    (target : canonical destination = true) :
    step (ripJump (i.lazyPointer - (i.trampoline + 6))) s = s.setRip destination := by
  apply imported_jump s _ _ live _ target
  rwa [pc, rebase_displacement]

theorem lazy_index (s : Cpu) (i : Image UInt8) (live : s.ms = none) :
    step ⟨.push .q (.imm (BitVec.ofNat 64 i.bindIndex)), 5⟩ s =
      (s.push .q (BitVec.ofNat 64 i.bindIndex)).setRip (s.rip + 5) := by
  have full (x : Val) : Value.trunc .q x = x := BitVec.and_allOnes
  simp [step, Cpu.stopped, live, Cpu.readOperand, full]

theorem lazy_cookie (base : Val) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = rebaseAddress base intelCommon) :
    step ⟨.lea .q .r11 {ripRel := true, disp := intelCookie - (intelCommon + 7)}, 7⟩ s =
      {s with rip := s.rip + 7
              regs := {s.regs with r11 := rebaseAddress base intelCookie}} := by
  rw [step_lea (s := s) (len := 7) .q .r11 _ live rfl]
  simp [Value.writeView, Regs.set, Ea.offset, pc, rebase_displacement]

theorem lazy_push_cookie (s : Cpu) (live : s.ms = none) :
    step ⟨.push .q (.reg .r11), 2⟩ s = (s.push .q s.regs.r11).setRip (s.rip + 2) :=
  Discv5.Bucket.X86_64.push_effect s .r11 2 live

theorem lazy_bind_jump (base api : Val) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = rebaseAddress base intelCommon + 9)
    (contents : s.mem.readSize .q (rebaseAddress base intelBinderSlot) = api)
    (target : canonical api = true) :
    step (ripJump (intelBinderSlot - (intelCommon + 15))) s = s.setRip api := by
  apply imported_jump s _ _ live _ target
  have offset : rebaseAddress base intelCommon + 9 + 6 = rebaseAddress base intelCommon + 15 := by
    rw [BitVec.add_assoc]
    rfl
  have rebased := rebase_displacement base intelCommon 15 intelBinderSlot
  rw [pc, offset, rebased]
  exact contents

def lazyHelper (i : Image UInt8) : List Instr :=
  [⟨.push .q (.imm (BitVec.ofNat 64 i.bindIndex)), 5⟩,
   ⟨.jmp (.rel (intelCommon - (i.helper + 10))), 5⟩,
   ⟨.lea .q .r11 {ripRel := true, disp := intelCookie - (intelCommon + 7)}, 7⟩,
   ⟨.push .q (.reg .r11), 2⟩,
   ripJump (intelBinderSlot - (intelCommon + 15))]

def lazyStack (base : Val) (i : Image UInt8) (s : Cpu) : Mem :=
  (s.mem.writeSize .q (s.regs.rsp - 8) (BitVec.ofNat 64 i.bindIndex)).writeSize .q
    (s.regs.rsp - 16) (rebaseAddress base intelCookie)

set_option maxRecDepth 4096 in
theorem lazy_helper (base binder : Val) (i : Image UInt8) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = rebaseAddress base i.helper)
    (common : canonical (rebaseAddress base intelCommon) = true)
    (target : canonical binder = true)
    (pointer : (lazyStack base i s).readSize .q (rebaseAddress base intelBinderSlot) = binder) :
    let resolved := lazyHelper i |>.foldl (fun t ins => step ins t) s
    resolved.rip = binder ∧ resolved.mem = lazyStack base i s ∧
      resolved.regs.rsp = s.regs.rsp - 16 ∧
      resolved.regs.rdi = s.regs.rdi ∧ resolved.regs.rsi = s.regs.rsi ∧
      resolved.regs.rdx = s.regs.rdx ∧ resolved.regs.rcx = s.regs.rcx ∧
      resolved.regs.r8 = s.regs.r8 ∧ resolved.regs.r9 = s.regs.r9 := by
  simp only [lazyHelper, List.foldl_cons, List.foldl_nil]
  rw [lazy_index s i live]
  let first := (s.push .q (BitVec.ofNat 64 i.bindIndex)).setRip (s.rip + 5)
  have firstLive : first.ms = none := live
  have toCommon : first.rip + 5 + (intelCommon - (i.helper + 10)) = rebaseAddress base intelCommon := by
    change s.rip + 5 + 5 + _ = _
    rw [pc]
    have offset : rebaseAddress base i.helper + 5 + 5 = rebaseAddress base i.helper + 10 := by
      rw [BitVec.add_assoc]
      rfl
    rw [offset, rebase_displacement]
  have firstJump :
      step ⟨.jmp (.rel (intelCommon - (i.helper + 10))), 5⟩ first =
        first.setRip (rebaseAddress base intelCommon) := by
    simp [step, Cpu.stopped, firstLive]
    change first.setRipChecked (first.rip + 5 + _) = _
    change first.setRipChecked (first.rip + (5 : Val) + (intelCommon - (i.helper + 10))) = _
    rw [toCommon]
    simp [Cpu.setRipChecked, Cpu.setRip, common]
  change (step _ (step _ (step _ (step _ first)))).rip = _ ∧ _
  rw [firstJump]
  let jump := first.setRip (rebaseAddress base intelCommon)
  have jumpLive : jump.ms = none := live
  rw [lazy_cookie base jump jumpLive rfl]
  let cookie : Cpu := {jump with
    rip := jump.rip + 7
    regs := {jump.regs with r11 := rebaseAddress base intelCookie}}
  have cookieLive : cookie.ms = none := live
  rw [lazy_push_cookie cookie cookieLive]
  let ready := (cookie.push .q cookie.regs.r11).setRip (cookie.rip + 2)
  have readyLive : ready.ms = none := live
  have readyPC : ready.rip = rebaseAddress base intelCommon + 9 := by
    change rebaseAddress base intelCommon + 7 + 2 = _
    rw [BitVec.add_assoc]
    rfl
  have readyMem : ready.mem = lazyStack base i s := by
    simp [ready, cookie, jump, first, lazyStack, Cpu.push, Cpu.setReg, Cpu.setRip, Cpu.writeMem,
      Value.writeView, Regs.get, Regs.set, BitVec.sub_sub]
  have readyPointer : ready.mem.readSize .q (rebaseAddress base intelBinderSlot) = binder := by
    rw [readyMem]
    exact pointer
  rw [lazy_bind_jump base binder ready readyLive readyPC readyPointer target]
  have registers (u : Cpu) (pc : Val) : (u.setRip pc).regs = u.regs := rfl
  have memory (u : Cpu) (pc : Val) : (u.setRip pc).mem = u.mem := rfl
  have address (u : Cpu) (pc : Val) : (u.setRip pc).rip = pc := rfl
  simp only [registers, memory, address, readyMem, true_and]
  simp [ready, cookie, jump, first, Cpu.push, Cpu.setReg, Cpu.setRip, Cpu.writeMem,
    Value.writeView, Regs.get, Regs.set, BitVec.sub_sub]

end Discv5.ShellReceive.MacOS.X86_64
