import Models.Discv5ENRTextDecodeARM64
import Proofs.Discv5ENRTextDecode
import Proofs.Discv5RLPHeaderARM64
import Proofs.Discv5CopyARM64Memory

set_option linter.unusedSimpArgs false

namespace Discv5.ENRTextDecode.ARM64

open Arm64 Discv5.Baseline
open Discv5.RLPHeader.ARM64 (add64 sub64)

theorem decoded_image : words.map decode = instructions.map some := by decide +kernel

theorem fetch_at {base : Address} {memory : Memory} (loaded : ImageLoaded base memory)
    (i : Fin 104) : (program base).fetchMem memory (base + BitVec.ofNat 64 (4 * i.val)) =
      some instructions[i.val]! := by
  obtain ⟨alignment, executable, word⟩ := loaded i
  have unhooked (address : Address) : (program base).externAt? address = none := rfl
  simp only [Program.fetchMem, unhooked, Option.isSome_none, Bool.false_eq_true, ite_false,
    alignment, ne_eq, not_true_eq_false, executable, Bool.not_true, word]
  have atI := congrArg (fun codes : List (Option Instr) => codes[i.val]!) decoded_image
  simpa [getElem!_pos, show i.val < words.length from i.isLt,
    show i.val < instructions.length from i.isLt] using atI

theorem Preserves.refl (s : State) : Preserves s s := ⟨rfl, fun _ _ => rfl⟩

theorem Preserves.trans {a b c : State} (ab : Preserves a b) (bc : Preserves b c) : Preserves a c :=
  ⟨bc.ambient.trans ab.ambient, fun i untouched => (bc.registers i untouched).trans (ab.registers i untouched)⟩

theorem Preserves.running {a b : State} (pres : Preserves a b) (live : a.status = .Running) :
    b.status = .Running := (congrArg State.status pres.ambient).trans live

theorem Preserves.stack {a b : State} (pres : Preserves a b) : b.sp = a.sp :=
  show (preservedEnv b).sp = (preservedEnv a).sp from congrArg State.sp pres.ambient

theorem Preserves.link {a b : State} (pres : Preserves a b) : link b = link a := by
  simpa [link, State.readReg64, Reg.lr] using pres.registers 30#5 (by unfold writable; decide)

theorem Retires.trans {base : Address} {a b c : State} {xs ys : List Access}
    (first : Retires base a xs b) (second : Retires base b ys c) : Retires base a (xs ++ ys) c := by
  induction first with
  | done => exact second
  | next i live fetched member step frame memory rest ih =>
    exact .next i live fetched member step frame memory (ih second)

theorem Retires.preserves {base : Address} {a b : State} {trace : List Access}
    (run : Retires base a trace b) : Preserves a b := by
  induction run with
  | done => exact .refl _
  | next _ _ _ _ _ frame _ _ ih => exact frame.trans ih

theorem retire_at {base : Address} {s t : State} {event : Access}
    (loaded : ImageLoaded base s.mem) (live : s.status = .Running) (i : Fin 104)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val))
    (obs : observe instructions[i.val]! s = event) (frame : Preserves s t)
    (memory : t.mem = applyWrite s.mem event) (step : (program base).evalInst instructions[i.val]! s = t) :
    Retires base s [event] t := by
  have fetched := fetch_at loaded i
  rw [← pc] at fetched
  have member : instructions[i.val]! ∈ instructions := by
    rw [getElem!_pos instructions i.val (show i.val < instructions.length from i.isLt)]
    exact List.getElem_mem i.isLt
  rw [← obs] at memory ⊢
  exact .next _ live fetched member step frame memory (.done _)

end Discv5.ENRTextDecode.ARM64
