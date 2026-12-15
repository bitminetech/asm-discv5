import Proofs.Discv5ShellReceiveMacOSX86LazyMapping

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellClose.X86_64.MacOS (ripJump)
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (read_word_unchanged writeN_outside)

set_option maxRecDepth 12000
set_option maxHeartbeats 2400000

namespace Binding

variable {base binder : Val} {i : Image UInt8} {u v w : Cpu} {m n : Mem}

def endHelper (i : Image UInt8) (s : Cpu) :=
  (lazyHelper i).foldl (fun t instruction => step instruction t) s

def staged (base binder : Val) (i : Image UInt8) (s : Cpu) :=
  {s with
    rip := binder
    mem := lazyStack base i s
    regs := {s.regs with rsp := s.regs.rsp-16, r11 := rebaseAddress base intelCookie}}

theorem jump_access (u : Cpu) (disp : Val) :
    observe u (ripJump disp) = ⟨u.rip,6,some (u.rip+6+disp,8),none⟩ := by
  simp [observe, ripJump, Ea.addr, Ea.offset]

def helperTrace (base pc sp : Val) : List Access :=
  let common := rebaseAddress base intelCommon
  [⟨pc,5,none,some (sp-8,8)⟩, ⟨pc+5,5,none,none⟩, ⟨common,7,none,none⟩,
   ⟨common+7,2,none,some (sp-16,8)⟩, ⟨common+9,6,some (rebaseAddress base intelBinderSlot,8),none⟩]

theorem helper_steps {s : Cpu} (a : Mapping base binder i s.mem)
    (live : s.ms = none) (pc : s.rip = rebaseAddress base i.helper)
    (one : Separate base i (s.regs.rsp-8)) (two : Separate base i (s.regs.rsp-16)) :
    ImportedExec base i s (helperTrace base s.rip s.regs.rsp) (endHelper i s) ∧ (endHelper i s).ms = none ∧
      BinderEntry base binder i (endHelper i s) ∧ endHelper i s = staged base binder i s := by
  have common := a.common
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
  let jump := first.setRip (rebaseAddress base intelCommon)
  have jumpLive : jump.ms = none := live
  let cookie : Cpu := {jump with
    rip := jump.rip + 7
    regs := {jump.regs with r11 := rebaseAddress base intelCookie}}
  have cookieLive : cookie.ms = none := live
  let ready := (cookie.push .q cookie.regs.r11).setRip (cookie.rip + 2)
  have readyLive : ready.ms = none := live
  have readyPC : ready.rip = rebaseAddress base intelCommon + 9 := by
    change rebaseAddress base intelCommon + 7 + 2 = _
    rw [BitVec.add_assoc]
    rfl
  have firstMap : Mapping base binder i first.mem :=
    a.write one (BitVec.ofNat 64 i.bindIndex)
  have readyMem : ready.mem = lazyStack base i s := by
    simp [ready,cookie,jump,first,lazyStack,Cpu.push,Cpu.setReg,Cpu.setRip,Cpu.writeMem,
      Value.writeView,Regs.get,Regs.set,BitVec.sub_sub]
  have lastMap : Mapping base binder i (lazyStack base i s) :=
    firstMap.write two (rebaseAddress base intelCookie)
  have finalMap : Mapping base binder i ready.mem := readyMem.symm ▸ lastMap
  have transfer := lazy_bind_jump base binder ready readyLive readyPC finalMap.binderSlot a.target
  have result : endHelper i s = ready.setRip binder := by
    simp only [endHelper,lazyHelper,List.foldl_cons,List.foldl_nil]
    rw [lazy_index s i live]
    change step _ (step _ (step _ (step _ first))) = _
    rw [firstJump,lazy_cookie base jump jumpLive rfl,lazy_push_cookie cookie cookieLive]
    exact transfer
  have keepLive (x : Cpu) (b : Val) (l : x.ms = none) : (x.setRip b).ms = none := l
  have transferLive := keepLive ready binder readyLive
  have active := Eq.trans (congrArg Cpu.ms result) transferLive
  refine ⟨?_,active,helper_binder_entry base binder i s live pc common a.target lastMap.binderSlot active,?_⟩
  case refine_2 =>
    refine result.trans ?_
    simp [staged,ready,cookie,jump,first,lazyStack,Cpu.push,Cpu.setReg,Cpu.setRip,Cpu.writeMem,
      Value.writeView,Regs.get,Regs.set,BitVec.sub_sub]
  refine (congrArg (fun v => ImportedExec base i s (helperTrace base s.rip s.regs.rsp) v) result).mpr ?_
  refine retire_cons a (address := i.helper) (bytes := i.helperCode.take 5)
    (by simp [importCode,a.lazySlot]) live pc (lazy_index s i live) rfl ?_
  refine retire_cons firstMap (address := i.helper+5) (bytes := i.helperCode.drop 5)
    (by simp [importCode,a.lazySlot]) firstLive ?_ firstJump rfl ?_
  · change s.rip + 5 = _
    rw [pc,rebase_add]
  refine retire_cons (u := jump) (binder := binder) (show Mapping base binder i jump.mem from firstMap)
    (address := intelCommon) (bytes := intelCommonCode.take 7)
    (by simp [importCode,a.lazySlot]) jumpLive rfl (lazy_cookie base jump jumpLive rfl) rfl ?_
  refine retire_cons (u := cookie) (show Mapping base binder i cookie.mem from firstMap)
    (address := intelCommon+7) (bytes := (intelCommonCode.drop 7).take 2)
    (by simp [importCode,a.lazySlot]) cookieLive (rebase_add _ _ _).symm
    (lazy_push_cookie cookie cookieLive) ?_ ?_
  · change Access.mk _ _ none (some (s.regs.rsp - 8#64 - 8#64, 8)) = _
    rw [BitVec.sub_sub]
    rfl
  refine retire_cons finalMap (address := intelCommon+9) (bytes := intelCommonCode.drop 9)
    (by simp [importCode,a.lazySlot]) readyLive (readyPC.trans (rebase_add _ _ _).symm) transfer ?_ (.done _)
  rw [jump_access, readyPC]
  have offset : rebaseAddress base intelCommon + 9 + 6 = rebaseAddress base intelCommon + 15 := by
    rw [BitVec.add_assoc]
    rfl
  rw [offset, rebase_displacement]

end Binding

end Discv5.ShellReceive.MacOS.X86_64
