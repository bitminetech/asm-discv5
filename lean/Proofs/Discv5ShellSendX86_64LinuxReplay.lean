import Requirements.Discv5ShellSendX86_64Linux
import Proofs.Discv5ENREndpointX86_64Memory
import X86.Theorems

namespace Discv5.ShellSend.X86_64.Linux

open X86 Discv5.Baseline
open Discv5.Zero.X86_64 (Grants)
open Discv5.ENREndpoint.X86_64 (region_offset)

set_option maxRecDepth 4000

def offset (i : Site) : Nat := linuxOffsets[i.val]!

theorem byte_within : ∀ i : Site, offset i + width i ≤ linuxImage.length := by decide +kernel

theorem width_pos : ∀ i : Site, 0 < width i := by decide +kernel

theorem slot_byte {g : Grants} {table socket action s} (e : Entry g table socket action s)
    (i : Site) (j : Nat) (h : j < width i) :
    (text s.rip).Contains (pcAt s.rip i + BitVec.ofNat 64 j) := by
  unfold pcAt
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply region_offset _ e.codeValid
  have full := byte_within i
  change offset i + j < linuxImage.length
  omega

theorem site_inside {g : Grants} {table socket action s} (e : Entry g table socket action s)
    (i : Site) : (text s.rip).Contains (pcAt s.rip i) := by
  simpa only [BitVec.add_zero] using slot_byte e i 0 (width_pos i)

theorem canonical_site {g : Grants} {table socket action s} (e : Entry g table socket action s)
    (i : Site) : canonical (pcAt s.rip i) = true :=
  (e.codeGrant _ (Or.inl (site_inside e i))).2

theorem frame_code {g : Grants} {table socket action s t} (e : Entry g table socket action s)
    (frame : Frame s t) : ∀ a, (text s.rip).Contains a ∨ (childText s.rip).Contains a →
    t.mem.read a = s.mem.read a := by
  intro a code
  apply frame
  rintro (stack | event)
  · rcases code with h | h
    · exact (e.codeApart _ (by simp)).1 _ h stack
    · exact (e.codeApart _ (by simp)).2 _ h stack
  · rcases code with h | h
    · exact (e.codeApart _ (by simp)).1 _ h event
    · exact (e.codeApart _ (by simp)).2 _ h event

theorem live_fetch {g : Grants} {table socket action initial s} (e : Entry g table socket action initial)
    (stable : Frame initial s) (i : Site) (pc : s.rip = pcAt initial.rip i) :
    fetch s (width i) = bytesAt i := by
  apply List.ext_getElem
  · have ideal := byte_within i
    change offset i + width i ≤ linuxImage.length at ideal
    simp only [fetch, List.length_map, List.length_range, bytesAt, archiveImage, List.length_take,
      List.length_drop, offsets]
    change width i = min (width i) (linuxImage.length - offset i)
    omega
  · intro j fits _
    have within : j < width i := by simpa [fetch] using fits
    have inside : offset i + j < linuxImage.length := by have := byte_within i; omega
    simp only [fetch, List.getElem_map, List.getElem_range, pc, bytesAt, archiveImage, offsets,
      List.getElem_take, List.getElem_drop]
    rw [frame_code e stable _ (.inl (slot_byte e i j within))]
    unfold pcAt
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    change UInt8.ofNat (initial.mem.read (initial.rip + BitVec.ofNat 64 (offset i + j))).toNat =
      linuxImage[offset i + j]
    rw [e.loaded _ inside, getElem!_pos linuxImage _ inside]
    exact UInt8.ofNat_toNat ..

theorem still_running {g : Grants} {table socket action} {initial s : Cpu}
    (e : Entry g table socket action initial) (i : Site) (pc : s.rip = pcAt initial.rip i) :
    s.rip ≠ continuation initial := by
  intro h
  apply e.returnOutside.1
  simpa only [← h, pc] using site_inside e i

theorem userStep {g : Grants} {table socket action initial s t} (e : Entry g table socket action initial)
    (c : SendCompletion) (i : Site) (instr : Instr)
    (native : archiveInstruction i = .user instr) (live : s.ms = none)
    (stable : Frame initial s) (pc : s.rip = pcAt initial.rip i) (exec : step instr s = t) :
    Replay c initial.rip (continuation initial) s [.ordinary (observe s instr)] [] t := by
  have bytes := live_fetch e stable i pc
  refine .ordinary i instr live (still_running e i pc) pc bytes ?_ exec (.done _)
  rw [bytes, archive_decode, native]

theorem Replay.append {c base stop s t u xs ys events results}
    (a : Replay c base stop s xs events t) (b : Replay c base stop t ys results u) :
    Replay c base stop s (xs ++ ys) (events ++ results) u := by
  induction a with
  | done => exact b
  | ordinary i instr live running pc bytes decoded retired tail ih =>
    exact .ordinary i instr live running pc bytes decoded retired (ih b)
  | child pc running completed tail ih =>
    rw [List.append_assoc]
    exact .child pc running completed (ih b)
  | syscall live running pc bytes decoded tail ih =>
    exact .syscall live running pc bytes decoded (ih b)

end Discv5.ShellSend.X86_64.Linux
