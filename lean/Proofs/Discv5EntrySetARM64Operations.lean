import Proofs.Discv5EntrySetARM64Frame

namespace Discv5.EntrySet.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (pushed savedBytes saved_length setupTrace offset_in)
open Discv5.Zero.ARM64 (Within)
open Discv5.Model.MsgField.ARM64 (eval_move eval_constant eval_load64 move constant writeAt)

set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

def marked (s : State) (site : Site) : Event := .caller ⟨sitePC s.pc site, none, none⟩

theorem move_at {initial s : State} (entry : Entry initial)
    (loaded : ImageLoaded initial.pc s.mem) (live : s.status = .Running)
    {i next : Site} (pc : s.pc = sitePC initial.pc i)
    (dst src : BitVec 5) (destination : dst ≠ 31#5)
    (op : instructions[i.val]! = move dst src) (advance : sitePC initial.pc i + 4#64 = sitePC initial.pc next) :
    Replay initial.pc (continuation initial) s [marked initial i]
      (writeAt s dst (s.readReg64 (.gpr src)) (sitePC initial.pc next)) := by
  have effect : (program initial.pc).evalInst instructions[i.val]! s =
      writeAt s dst (s.readReg64 (.gpr src)) (sitePC initial.pc next) := by
    rw [op]
    change execInstWithSvc noSyscalls (move dst src) s = _
    rw [eval_move s dst src destination, pc, advance]
  have retired := retire_body entry i loaded live pc effect
  rw [op] at retired
  change Replay initial.pc (continuation initial) s [.caller ⟨s.pc, none, none⟩] _ at retired
  rwa [pc] at retired

theorem constant_at {initial s : State} (entry : Entry initial)
    (loaded : ImageLoaded initial.pc s.mem) (live : s.status = .Running)
    {i next : Site} (pc : s.pc = sitePC initial.pc i)
    (dst : BitVec 5) (value : BitVec 16) (destination : dst ≠ 31#5)
    (op : instructions[i.val]! = constant dst value) (advance : sitePC initial.pc i + 4#64 = sitePC initial.pc next) :
    Replay initial.pc (continuation initial) s [marked initial i]
      (writeAt s dst (value.zeroExtend 64) (sitePC initial.pc next)) := by
  have effect : (program initial.pc).evalInst instructions[i.val]! s =
      writeAt s dst (value.zeroExtend 64) (sitePC initial.pc next) := by
    rw [op]
    change execInstWithSvc noSyscalls (constant dst value) s = _
    rw [eval_constant s dst value destination, pc, advance]
  have retired := retire_body entry i loaded live pc effect
  rw [op] at retired
  change Replay initial.pc (continuation initial) s [.caller ⟨s.pc, none, none⟩] _ at retired
  rwa [pc] at retired

theorem word_load_at {initial s : State} (entry : Entry initial)
    (loaded : ImageLoaded initial.pc s.mem) (live : s.status = .Running)
    {i next : Site} (pc : s.pc = sitePC initial.pc i)
    (dst src : BitVec 5) (destination : dst ≠ 31#5) (off a : Address)
    (addr : s.readReg64 (.gpr src) + off = a) (reads : s.mem.canRead a 8 = true)
    (op : instructions[i.val]! = .ldr .W64 .X64 false (.gpr dst) (.Offset (.gpr src) off))
    (advance : sitePC initial.pc i + 4#64 = sitePC initial.pc next) :
    Replay initial.pc (continuation initial) s [.caller ⟨sitePC initial.pc i, some (a, 8), none⟩]
      (writeAt s dst (s.mem.read64 a) (sitePC initial.pc next)) := by
  have effect : (program initial.pc).evalInst instructions[i.val]! s =
      writeAt s dst (s.mem.read64 a) (sitePC initial.pc next) := by
    rw [op]
    change execInstWithSvc noSyscalls (.ldr .W64 .X64 false (.gpr dst) (.Offset (.gpr src) off)) s = _
    rw [eval_load64 s dst src off destination (addr.symm ▸ reads), addr, pc, advance]
  have retired := retire_body entry i loaded live pc effect
  rw [op] at retired
  change Replay initial.pc (continuation initial) s [.caller ⟨s.pc, some (s.readReg64 (.gpr src) + off, 8), none⟩] _ at retired
  rwa [pc, addr] at retired

end Discv5.EntrySet.ARM64
