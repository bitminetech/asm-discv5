import Proofs.Discv5WakeupRISCV64Fetch

namespace Discv5.Wakeup.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement Access)

def datum (s : Machine) : regidx → Address
  | .Regidx 2 => (s.regs.get? .x2).getD 0
  | .Regidx 6 => (s.regs.get? .x6).getD 0
  | .Regidx 9 => (s.regs.get? .x9).getD 0
  | .Regidx 10 => (s.regs.get? .x10).getD 0
  | .Regidx 26 => (s.regs.get? .x26).getD 0
  | _ => 0

def effectiveAddress (s : Machine) (site : Site) : Address :=
  match site.scalar with
  | .STORE (imm, _, reg, _) | .LOAD (imm, reg, _, _, _) => datum s reg + imm.signExtend 64
  | _ => 0

def observed (s : Machine) (pc : Address) (site : Site) : Access :=
  Discv5.Bucket.RISCV64.observe pc site (effectiveAddress s site)

inductive Replay (base stop : Address) : Machine → List Access → Machine → Prop where
  | done (s : Machine) : Replay base stop s [] s
  | next {s t u : Machine} {tail : List Access} (site : Site) (member : site ∈ sites)
      (pc : s.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
      (inside : base + BitVec.ofNat 64 site.offset ≠ stop)
      (fetched : (LeanRV64D.Functions.fetch ()).run s = .ok site.encoding.fetchResult s)
      (decoded : site.encoding.decode.run s = .ok site.instr s)
      (retired : (retireDecoded site.encoding.width site.instr).run s = .ok true t)
      (rest : Replay base stop t tail u) :
    Replay base stop s (observed s (base + BitVec.ofNat 64 site.offset) site :: tail) u

theorem Replay.append {base stop : Address} {s t u : Machine} {head tail : List Access}
    (a : Replay base stop s head t) (b : Replay base stop t tail u) : Replay base stop s (head ++ tail) u := by
  induction a with
  | done => exact b
  | next site member pc inside fetched decoded retired _ ih =>
    exact .next site member pc inside fetched decoded retired (ih b)

abbrev Index := Fin 42
def siteAt (i : Index) : Site := sites[i.val]'(by exact i.isLt)
theorem site_mem (i : Index) : siteAt i ∈ sites := List.getElem_mem i.isLt

def sitePC (base : Address) (i : Index) : Address := base + BitVec.ofNat 64 (siteAt i).offset
def fallthrough (base : Address) (i : Index) : Address := sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width

def prepared (base : Address) (i : Index) (s : Machine) : Machine := put s .nextPC (fallthrough base i)

theorem adjacent (base : Address) (i j : Index)
    (offset : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    fallthrough base i = sitePC base j := by
  unfold fallthrough sitePC
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, offset]

structure Cursor (p : Placement) (initial : Machine) (base : Address) (i : Index) (s : Machine) : Prop where
  frame : Frame p initial s
  pc : s.regs.get? .PC = some (sitePC base i)

theorem Cursor.one {p : Placement} {initial s updated : Machine} {base : Address} {i : Index}
    (entry : FrameEntry p initial base) (cursor : Cursor p initial base i s)
    (effect : (executeScalar (siteAt i).scalar).run (prepared base i s) = .ok (.Retire_Success ()) updated)
    (dest : Address) (nextPC : updated.regs.get? .nextPC = some dest) :
    Replay base (link initial) s [observed s (sitePC base i) (siteAt i)] (put updated .PC dest) := by
  obtain ⟨compressed, pads⟩ := entry.platform.profile s cursor.frame.stable
  have member := site_mem i
  have fetch := actual_fetch entry cursor.frame member cursor.pc
  have decode := decoded s compressed pads member
  have native : (retireDecoded (siteAt i).encoding.width (siteAt i).instr).run s = .ok true (put updated .PC dest) := by
    have getPC : (get_arch_pc ()).run s = .ok (sitePC base i) s := run_read s .PC _ cursor.pc
    unfold prepared fallthrough at effect
    simp only [retireDecoded, run_bind, getPC, run_next_pc, scalar_of_site member, effect,
      run_tick _ _ nextPC, run_pure]
  have away : sitePC base i ≠ link initial := by
    intro eq
    have fits : (siteAt i).offset + 1 ≤ 142 := by have h := (geometry member).2; omega
    have span := Discv5.Action.RISCV64.region_span entry.callerValid fits
    have inside : (callerCode base).Contains (sitePC base i) := by simpa [sitePC] using span 0 (by decide)
    exact entry.linkOutside (eq ▸ inside)
  exact .next _ member cursor.pc away fetch decode native (.done _)

def event (base : Address) (i : Index) (data : Address := 0) : Access :=
  Discv5.Bucket.RISCV64.observe (sitePC base i) (siteAt i) data

end Discv5.Wakeup.RISCV64
