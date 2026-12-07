import Proofs.Discv5EntrySetARM64Operations

namespace Discv5.EntrySet.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (wordBytes write64_bytes)
open Discv5.Zero.ARM64 (Within)

def storeAt (s : State) (m : Memory) (pc : Address) : State := (s.setMem m).setPC pc

theorem store_byte_at {initial s : State} (entry : Entry initial)
    (frame : DataFrame initial s.mem) (live : s.status = .Running)
    {i next : Site} (pc : s.pc = sitePC initial.pc i)
    (src base : BitVec 5) (offset address : Address) (effective : s.readReg64 (.gpr base) + offset = address)
    (enc : instructions[i.val]! = .str .B8 (.gpr src) (.Offset (.gpr base) offset))
    (advance : sitePC initial.pc i + 4#64 = sitePC initial.pc next)
    (allowed : s.mem.canWrite address 1 = true) (inside : (table initial).Contains address) :
    let nextMem := s.mem.write8 address ((s.readReg64 (.gpr src)).truncate 8)
    Replay initial.pc (continuation initial) s [.caller ⟨sitePC initial.pc i, none, some (address, 1)⟩]
      (storeAt s nextMem (sitePC initial.pc next)) ∧ DataFrame initial nextMem := by
  let data := (s.readReg64 (.gpr src)).truncate 8
  let nextMem := s.mem.write8 address data
  have step : (program initial.pc).evalInst instructions[i.val]! s = storeAt s nextMem (sitePC initial.pc next) := by
    rw [enc]
    change (if !(s.mem.canWrite (s.readReg64 (.gpr base) + offset) 1) then _ else _) = _
    rw [effective, allowed]
    change (s.setMem nextMem).setPC (s.pc + 4#64) = _
    rw [pc, advance]
    rfl
  have retired := retire_body entry i (frame.caller_image entry) live pc step
  rw [enc] at retired
  change Replay initial.pc (continuation initial) s
    [.caller ⟨s.pc, none, some (s.readReg64 (.gpr base) + offset, 1)⟩] _ at retired
  rw [pc, effective] at retired
  refine ⟨retired, ?_⟩
  have nextFrame := frame.write address [data] (fun a hit => by
    obtain ⟨k, bound, eq⟩ := hit
    have zero : k = 0 := by change k < 1 at bound; omega
    subst k
    simp only [BitVec.add_zero] at eq
    exact .inr (eq.symm ▸ inside))
  exact nextFrame

theorem store_word_at {initial s : State} (entry : Entry initial)
    (frame : DataFrame initial s.mem) (live : s.status = .Running)
    {i next : Site} (pc : s.pc = sitePC initial.pc i)
    (src base : BitVec 5) (offset address : Address) (effective : s.readReg64 (.gpr base) + offset = address)
    (enc : instructions[i.val]! = .str .X64 (.gpr src) (.Offset (.gpr base) offset))
    (advance : sitePC initial.pc i + 4#64 = sitePC initial.pc next)
    (allowed : s.mem.canWrite address 8 = true) (inside : Span (table initial) address 8) :
    let nextMem := s.mem.write64 address (s.readReg64 (.gpr src))
    Replay initial.pc (continuation initial) s [.caller ⟨sitePC initial.pc i, none, some (address, 8)⟩]
      (storeAt s nextMem (sitePC initial.pc next)) ∧ DataFrame initial nextMem := by
  let data := s.readReg64 (.gpr src)
  let nextMem := s.mem.write64 address data
  have step : (program initial.pc).evalInst instructions[i.val]! s = storeAt s nextMem (sitePC initial.pc next) := by
    rw [enc]
    change (if !(s.mem.canWrite (s.readReg64 (.gpr base) + offset) 8) then _ else _) = _
    rw [effective, allowed]
    change (s.setMem nextMem).setPC (s.pc + 4#64) = _
    rw [pc, advance]
    rfl
  have retired := retire_body entry i (frame.caller_image entry) live pc step
  rw [enc] at retired
  change Replay initial.pc (continuation initial) s
    [.caller ⟨s.pc, none, some (s.readReg64 (.gpr base) + offset, 8)⟩] _ at retired
  rw [pc, effective] at retired
  refine ⟨retired, ?_⟩
  change DataFrame initial (s.mem.write64 address data)
  rw [write64_bytes]
  exact frame.write address (wordBytes data) (fun _ ⟨k, bound, eq⟩ => .inr (eq.symm ▸ inside k bound))

end Discv5.EntrySet.ARM64
