import Requirements.Discv5ShellCloseX86_64Linux
import Proofs.Discv5ENREndpointX86_64Memory
import X86.Theorems

namespace Discv5.ShellClose.X86_64.Linux

open X86 Discv5.Baseline Discv5.ShellClose.Linux
open Discv5.ENREndpoint.X86_64 (region_offset)

theorem byte_within : ∀ i : Slot, offset i + width i ≤ image.length := by decide +kernel

theorem image_decode : ∀ i : Slot, decode (bytesAt i) = some (instruction i) := by decide +kernel

def CodeStable (initial s : Cpu) : Prop :=
  ∀ a, (text initial.rip).Contains a → s.mem.read a = initial.mem.read a

theorem slotByte {g : Grants} {owned : Option Socket} {table : DescriptorTable} {s : Cpu} (e : Entry g owned table s) (i : Slot) (j : Nat) (h : j < width i) :
    (text s.rip).Contains (pcAt s.rip i + BitVec.ofNat 64 j) := by
  unfold pcAt
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply region_offset _ e.codeValid
  have full := byte_within i
  change offset i + j < image.length
  omega

theorem liveFetch {g : Grants} {owned : Option Socket} {table : DescriptorTable} {initial s : Cpu} (e : Entry g owned table initial)
    (stable : CodeStable initial s) (i : Slot) (pc : s.rip = pcAt initial.rip i) :
    fetch s (width i) = bytesAt i := by
  apply List.ext_getElem
  · simp [fetch, bytesAt]
    have := byte_within i
    omega
  · intro j fits _
    have within : j < width i := by simpa [fetch] using fits
    have inside : offset i + j < image.length := by have := byte_within i; omega
    simp only [fetch, List.getElem_map, List.getElem_range, pc, bytesAt,
      List.getElem_take, List.getElem_drop]
    rw [stable _ (slotByte e i j within)]
    unfold pcAt
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, e.loaded _ inside, getElem!_pos image _ inside]
    exact UInt8.ofNat_toNat ..

theorem insideText {g : Grants} {owned : Option Socket} {table : DescriptorTable} {initial s : Cpu} (e : Entry g owned table initial)
    (i : Slot) (pc : s.rip = pcAt initial.rip i) : s.rip ≠ continuation initial := by
  intro stop
  have start := region_offset _ e.codeValid (offset i) (by
    have := byte_within i
    have pos : ∀ i : Slot, 0 < width i := by decide +kernel
    have := pos i
    change offset i < image.length
    omega)
  change (text initial.rip).Contains (pcAt initial.rip i) at start
  rw [← pc, stop] at start
  exact e.returnOutside start

theorem userStep {g : Grants} {owned : Option Socket} {table : DescriptorTable} {initial s t : Cpu} (e : Entry g owned table initial) (c : CloseCompletion)
    (i : Slot) (insn : Instr) (native : instruction i = .user insn)
    (live : s.ms = none) (stable : CodeStable initial s) (atPC : s.rip = pcAt initial.rip i)
    (runs : step insn s = t) :
    Replay c initial.rip (continuation initial) s [userEvent s i] t := by
  have fetched := liveFetch e stable i atPC
  refine .ordinary i insn live (insideText e i atPC) atPC ?_ fetched ?_ runs (.done _)
  · intro same
    subst i
    cases native
  · rw [fetched, image_decode, native]

theorem trapStep {g : Grants} {owned : Option Socket} {table : DescriptorTable} {initial s : Cpu} (e : Entry g owned table initial) (c : CloseCompletion)
    (live : s.ms = none) (stable : CodeStable initial s) (atPC : s.rip = pcAt initial.rip trapSlot)
    (number : s.regs.rax = 3) :
    Replay c initial.rip (continuation initial) s [closeEvent s] (completeClose c s) := by
  have bytes := liveFetch e stable trapSlot atPC
  change fetch s 2 = bytesAt trapSlot at bytes
  exact .close live (insideText e _ atPC) atPC bytes (by rw [bytes]; rfl) number (.done _)

theorem Replay.append {c : CloseCompletion} {base stop : Val} {s t u : Cpu}
    {xs ys : List Observation} (a : Replay c base stop s xs t) (b : Replay c base stop t ys u) :
    Replay c base stop s (xs ++ ys) u := by
  induction a with
  | done => exact b
  | ordinary i insn live running pc guard bytes decoded retire tail ih =>
    exact .ordinary i insn live running pc guard bytes decoded retire (ih b)
  | close live running pc bytes decoded number tail ih =>
    exact .close live running pc bytes decoded number (ih b)

end Discv5.ShellClose.X86_64.Linux
