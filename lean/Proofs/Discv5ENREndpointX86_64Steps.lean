import Proofs.Discv5ENREndpointX86_64Memory
import X86.Theorems

namespace Discv5.ENREndpoint.X86_64

open X86 Discv5.Baseline

structure Stable (s t : Cpu) : Prop where
  frame : Frame s t.mem
  kept : kept t = kept s
  stack : t.regs.rsp = s.regs.rsp

theorem Stable.refl (s : Cpu) : Stable s s := ⟨Frame.refl s, rfl, rfl⟩

theorem Stable.running {g : Grants} {s t : Cpu} (stable : Stable s t) (entry : Entry g s) :
    t.ms = none :=
  (congrArg Cpu.ms stable.kept).trans entry.live

theorem Stable.source {s t : Cpu} (stable : Stable s t) : source t = source s :=
  show (X86_64.kept t).regs.rdi = (X86_64.kept s).regs.rdi from congrArg (fun x : Cpu => x.regs.rdi) stable.kept

theorem Stable.destination {s t : Cpu} (stable : Stable s t) : destination t = destination s :=
  show (X86_64.kept t).regs.rsi = (X86_64.kept s).regs.rsi from congrArg (fun x : Cpu => x.regs.rsi) stable.kept

set_option maxRecDepth 4096 in
theorem siteInside (s : Cpu) (valid : (code s).Valid) (i : Site) : (code s).Contains (sitePC s.rip i) := by
  have offsetsBound : ∀ n ∈ offsets, n < Image.x86_64.length := by decide +kernel
  have member : offsets[i.val] ∈ offsets := List.getElem_mem i.isLt
  have inside := offsetsBound _ member
  unfold sitePC
  rw [getElem!_pos offsets _ (show i.val < offsets.length from i.isLt)]
  exact region_offset (code s) valid _ inside

theorem siteCanonical {g : Grants} {s : Cpu} (entry : Entry g s) (i : Site) :
    canonical (sitePC s.rip i) = true :=
  (entry.codeGrant _ (siteInside s entry.codeValid i)).1

def Segment (s t u : Cpu) (sites : List Site) : Prop :=
  Replay s.rip (continuation s) t (sites.map (observationAt s)) u

theorem Segment.append {s t u v : Cpu} {a b : List Site}
    (first : Segment s t u a) (last : Segment s u v b) : Segment s t v (a ++ b) := by
  unfold Segment at *
  rw [List.map_append]
  exact first.append last

theorem oneSite {g : Grants} {s t u : Cpu} (entry : Entry g s) (stable : Stable s t) (i : Site)
    (pc : t.rip = sitePC s.rip i) (obs : observe t (instructionAt i) = observationAt s i)
    (effect : step (instructionAt i) t = u) :
    Segment s t u [i] := by
  have decoded : fetch s.rip t = some (instructionAt i) := by
    simpa only [instructionAt, getElem!_pos instructions i.val (show i.val < instructions.length from i.isLt)] using
      fetch_site s.rip t i.val i.isLt (stable.frame.image entry)
        (by simpa only [sitePC, getElem!_pos offsets i.val (show i.val < offsets.length from i.isLt)] using pc)
  have before (h : t.rip = continuation s) : False :=
    entry.returnOutside ((pc.symm.trans h) ▸ siteInside s entry.codeValid i)
  change Replay s.rip (continuation s) t [observationAt s i] u
  rw [← obs, ← effect]
  exact .next (stable.running entry) before decoded (.done _)

theorem step_storeImm (s : Cpu) (len : Nat) (ea : Ea) (value : Val)
    (live : s.ms = none) (unlocked : ea.lock = false) :
    step ⟨.mov .q (.mem ea) (.imm value), len⟩ s =
      { s with
        mem := s.mem.writeSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len)) value
        rip := s.rip + BitVec.ofNat 64 len} := by
  simp [step, Cpu.stopped, live, unlocked, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Value.trunc, Size.mask]
  rw [show 18446744073709551615#64 = BitVec.allOnes 64 from rfl, BitVec.and_allOnes]

def returned (s t : Cpu) : Cpu :=
  {t with regs := {t.regs with rsp := s.regs.rsp + 8#64}, rip := continuation s}

theorem return_effect {g : Grants} {s t : Cpu} (entry : Entry g s) (stable : Stable s t) (len : Nat) :
    step ⟨.ret, len⟩ t = returned s t := by
  have slot : t.readMem .q (t.regs.get .rsp) = continuation s := by
    change t.mem.readSize .q t.regs.rsp = continuation s
    rw [stable.stack]
    exact stable.frame.returnSlot entry
  rw [step_ret_taken (stable.running entry) (by rw [slot]; exact entry.returnCanonical), slot]
  simp [returned, Cpu.setReg, Regs.get, Regs.set, stable.stack, Value.writeView_q]

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem observation_fixed {s t : Cpu} (stable : Stable s t) (i : Site)
    (pc : t.rip = sitePC s.rip i) :
    observe t (instructionAt i) = observationAt s i := by
  have src : t.regs.rdi = s.regs.rdi := stable.source
  have dst : t.regs.rsi = s.regs.rsi := stable.destination
  have idx : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨
    i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 ∨
    i.val = 11 ∨ i.val = 12 ∨ i.val = 13 ∨ i.val = 14 ∨ i.val = 15 ∨ i.val = 16 ∨
    i.val = 17 ∨ i.val = 18 ∨ i.val = 19 ∨ i.val = 20 ∨ i.val = 21 ∨ i.val = 22 ∨
    i.val = 23 ∨ i.val = 24 ∨ i.val = 25 ∨ i.val = 26 ∨ i.val = 27 ∨ i.val = 28 ∨
    i.val = 29 ∨ i.val = 30 ∨ i.val = 31 ∨ i.val = 32 ∨ i.val = 33 ∨ i.val = 34 ∨ i.val = 35 ∨ i.val = 36 ∨ i.val = 37 ∨ i.val = 38 := by omega
  have atIndex (n : Nat) (eq : i.val = n) : i = ⟨n, eq ▸ i.isLt⟩ := Fin.ext eq
  rcases idx with eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq |
    eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq
  all_goals
    have index := atIndex _ eq
    rw [index] at pc ⊢
    simp [observe, observationAt, instructionAt, instructions, Ea.addr, Ea.offset, Cpu.segBase,
      Regs.get, source, destination, Size.bytes, src, dst, pc, stable.stack]

end Discv5.ENREndpoint.X86_64
