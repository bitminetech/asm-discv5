import Models.Discv5ShellClockX86_64WindowsBoundary
import Proofs.Discv5ENREndpointX86_64Memory
import X86.Theorems

namespace Discv5.ShellClock.X86_64.Windows
open X86 Discv5.Baseline
open Discv5.ShellNow.X86_64.Windows (Grants)
open Discv5.ENREndpoint.X86_64 (region_offset)

def offset (i : Slot) : Nat := offsets[i.val]!

theorem byte_within : ∀ i : Slot, offset i + width i ≤ image.length := by decide +kernel

theorem bytes_length : ∀ i : Slot, (bytesAt i).length = width i := by decide +kernel

def CodeStable (initial s : Cpu) : Prop :=
  ∀ a, (text initial.rip).Contains a → s.mem.read a = initial.mem.read a

theorem slotByte {g : Grants} {clockAPI rngAPI : Val} {s : Cpu} (e : Entry g clockAPI rngAPI s)
    (i : Slot) (j : Nat) (h : j < width i) :
    (text s.rip).Contains (pcAt s.rip i + BitVec.ofNat 64 j) := by
  unfold pcAt
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have valid : (text s.rip).Valid := e.valid _ (by simp)
  apply region_offset _ valid
  have full := byte_within i
  change offset i + j < image.length
  omega

theorem liveFetch {g : Grants} {clockAPI rngAPI : Val} {initial s : Cpu}
    (e : Entry g clockAPI rngAPI initial) (stable : CodeStable initial s)
    (i : Slot) (pc : s.rip = pcAt initial.rip i) : fetched s (width i) = bytesAt i := by
  apply List.ext_getElem
  · simpa [fetched] using (bytes_length i).symm
  · intro j fits _
    have within : j < width i := by simpa [fetched] using fits
    have inside : offset i + j < image.length := by have := byte_within i; omega
    simp only [fetched, List.getElem_map, List.getElem_range, pc, bytesAt,
      List.getElem_take, List.getElem_drop]
    rw [stable _ (slotByte e i j within)]
    unfold pcAt
    unfold offset at inside
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, e.main _ inside, getElem!_pos image _ inside]
    exact UInt8.ofNat_toNat ..

theorem slot_in_text {g : Grants} {clockAPI rngAPI : Val} {s : Cpu}
    (e : Entry g clockAPI rngAPI s) (i : Slot) : (text s.rip).Contains (pcAt s.rip i) := by
  have positive : ∀ i : Slot, 0 < width i := by decide +kernel
  simpa using slotByte e i 0 (positive i)

theorem child_outside_text {g : Grants} {clockAPI rngAPI : Val} {s : Cpu}
    (e : Entry g clockAPI rngAPI s) : ¬ (text s.rip).Contains (childBase s.rip) := by
  have valid : (childText s.rip).Valid := e.valid _ (by simp)
  have member : (childText s.rip).Contains (childBase s.rip) := by
    have h := region_offset _ valid 0 (by decide : 0 < Discv5.ShellNow.X86_64.Windows.image.length)
    simpa [childText] using h
  intro inside
  exact e.callerChildApart _ inside member

theorem slot_guards {g : Grants} {clockAPI rngAPI stop : Val} {initial s : Cpu}
    (e : Entry g clockAPI rngAPI initial) (i : Slot) (pc : s.rip = pcAt initial.rip i)
    (stopOutside : ¬ (text initial.rip).Contains stop) : s.rip ≠ stop ∧ s.rip ≠ rngAPI := by
  have inside := slot_in_text e i
  rw [← pc] at inside
  constructor
  · intro eq; exact stopOutside (eq ▸ inside)
  · intro eq
    have apiOutside := e.apiOutside rngAPI (by simp) (text initial.rip) (by simp)
    exact apiOutside (eq ▸ inside)

theorem userStep {g : Grants} {clockAPI rngAPI stop : Val} {initial s t : Cpu}
    (e : Entry g clockAPI rngAPI initial) (r : RandomCompletion) (i : Slot)
    (live : s.ms = none) (running : s.rip ≠ stop) (outside : s.rip ≠ rngAPI)
    (stable : CodeStable initial s) (atPC : s.rip = pcAt initial.rip i)
    (runs : step (instruction i) s = t) :
    Replay r rngAPI initial.rip stop (output initial) s [observe s (instruction i)] t := by
  have bytes := liveFetch e stable i atPC
  exact .ordinary i (instruction i) live running outside atPC bytes
    (by rw [bytes, image_decode]) runs (.done _)

theorem Replay.append {r : RandomCompletion} {api base stop dest : Val} {s t u : Cpu}
    {xs ys : List Observation} (a : Replay r api base stop dest s xs t)
    (b : Replay r api base stop dest t ys u) : Replay r api base stop dest s (xs ++ ys) u := by
  induction a with
  | done => exact b
  | ordinary i insn live running outside pc bytes decoded retired tail ih =>
    exact .ordinary i insn live running outside pc bytes decoded retired (ih b)
  | loader live running outside pc bytes retired tail ih =>
    exact .loader live running outside pc bytes retired (ih b)
  | system live running atAPI permitted tail ih =>
    exact .system live running atAPI permitted (ih b)

end Discv5.ShellClock.X86_64.Windows
