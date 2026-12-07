import Models.Discv5ENRTextDecodeX86_64
import Proofs.Discv5BucketX86_64Memory
import X86.Theorems

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000

namespace Discv5.ENRTextDecode.X86_64

open X86 Discv5.Baseline

theorem fetch_at {base : Address} {s : Cpu} (loaded : ImageLoaded base s.mem)
    (i : Fin 119) (ip : s.rip = base + BitVec.ofNat 64 offsets[i.val]!) :
    fetch base s = some instructions[i.val]! := by
  have within : offsets[i.val]! < 2^64 :=
    (show ∀ j : Fin 119, offsets[j.val]! < 2^64 from by decide +kernel) i
  have diff : s.rip - base = BitVec.ofNat 64 offsets[i.val]! := by
    rw [ip, BitVec.add_comm, BitVec.add_sub_cancel]
  unfold fetch
  rw [loaded, diff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt within]
  have commutes := congrArg (fun xs : List (Option Instr) => xs[i.val]!) decoded_image
  simpa [getElem!_pos, show i.val < offsets.length from i.isLt,
    show i.val < instructions.length from i.isLt] using commutes

theorem Retires.trans {base : Address} {a b c : Cpu} {xs ys : List Access}
    (first : Retires base a xs b) (second : Retires base b ys c) : Retires base a (xs ++ ys) c := by
  induction first with
  | done => exact second
  | next i live fetched member step frame mem tail ih =>
    exact .next i live fetched member step frame mem (ih second)

open Discv5.Bucket.X86_64 (offset_in writeN_outside)

theorem Retires.frame {base : Address} {a b : Cpu} {events : List Access}
    (run : Retires base a events b) : protectedEnvironment b = protectedEnvironment a := by
  induction run with
  | done => rfl
  | next _ _ _ _ _ env _ _ ih => exact ih.trans env

def sitePC (base : Address) (i : Fin 119) : Address := base + BitVec.ofNat 64 offsets[i.val]!
def instructionAt (i : Fin 119) : Instr := instructions[i.val]!
def retire (i : Fin 119) (s : Cpu) : Cpu := step (instructionAt i) s

structure Cursor (base : Address) (i : Fin 119) (s : Cpu) : Prop where
  loaded : ImageLoaded base s.mem
  live : s.ms = none
  rip : s.rip = sitePC base i

structure Effect (s t : Cpu) (ip : Address) (regs : Regs) (event : Access) : Prop where
  rip : t.rip = ip
  registers : t.regs = regs
  environment : protectedEnvironment t = protectedEnvironment s
  memory : t.mem = write s.mem event

theorem Effect.live {s t : Cpu} {ip : Address} {regs : Regs} {event : Access}
    (effect : Effect s t ip regs event) (alive : s.ms = none) : t.ms = none :=
  (congrArg Cpu.ms effect.environment).trans alive

theorem retire_at {base : Address} {s : Cpu} {i : Fin 119} (start : Cursor base i s)
    {ip : Address} {regs : Regs} {ev : Access} (effect : Effect s (retire i s) ip regs ev)
    (obs : observe (instructionAt i) s = ev) :
    Retires base s [ev] (retire i s) := by
  have member : instructionAt i ∈ instructions := by
    unfold instructionAt
    rw [getElem!_pos instructions i.val (show i.val < instructions.length from i.isLt)]
    exact List.getElem_mem i.isLt
  rw [← obs]
  exact .next _ start.live (fetch_at start.loaded i start.rip) member rfl effect.environment
    (obs ▸ effect.memory) (.done _)

theorem goto {base : Address} {s : Cpu} {i next : Fin 119} (start : Cursor base i s)
    (regs : Regs) (ev : Access) (effect : Effect s (retire i s) (sitePC base next) regs ev)
    (obs : observe (instructionAt i) s = ev)
    (image : ImageLoaded base (write s.mem ev)) :
    Retires base s [ev] (retire i s) ∧ Cursor base next (retire i s) := by
  exact ⟨retire_at start effect obs, ⟨effect.memory ▸ image, effect.live start.live, effect.rip⟩⟩

theorem offset_add (base : Address) (a b : Nat) :
    base + BitVec.ofNat 64 a + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a+b) := by
  rw [BitVec.add_assoc,BitVec.ofNat_add]

set_option maxRecDepth 20000 in
theorem image_after_write {base addr value : Address} {m : Mem} {width : Nat}
    (image : ImageLoaded base m)
    (apart : ∀ i < byteImage.length, ∀ j < width, base + BitVec.ofNat 64 i ≠ addr + BitVec.ofNat 64 j) :
    ImageLoaded base (m.writeN addr value width) := by
  have equal : memoryImage base (m.writeN addr value width) = memoryImage base m := by
    unfold memoryImage
    apply List.map_congr_left
    intro i hi
    rw [writeN_outside _ _ _ _ _ (apart _ (List.mem_range.mp hi))]
  exact equal.trans image

theorem word_read_unchanged {m : Mem} {dest addr value : Address} {len width : Nat}
    (apart : ∀ i < len, ∀ j < width, addr + BitVec.ofNat 64 i ≠ dest + BitVec.ofNat 64 j) :
    (m.writeN dest value width).readN addr len = m.readN addr len := by
  induction len generalizing addr with
  | zero => rfl
  | succ len ih =>
    unfold Mem.readN
    rw [writeN_outside _ _ _ _ _ (by simpa using apart 0 (by omega))]
    rw [ih]
    intro i hi j hj
    rw [BitVec.add_assoc]
    change addr + (BitVec.ofNat 64 1 + BitVec.ofNat 64 i) ≠ _
    rw [← BitVec.ofNat_add]
    exact apart (1+i) (by omega) j hj

end Discv5.ENRTextDecode.X86_64
