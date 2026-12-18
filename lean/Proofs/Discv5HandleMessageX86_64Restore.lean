import Proofs.Discv5HandleMessageX86_64Save
import Models.Discv5NodeAddX86_64Contract

set_option maxRecDepth 4096

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (pop_effect return_effect immediate_add offset_in)
open Discv5.NodeAdd.X86_64 (Access continuation spillRegister spillAddress spill_one_less
  Nonvolatile platformState)

structure Cursor (initial : Cpu) (i : Site) (s : Cpu) : Prop where
  pc : s.rip = sitePC initial.rip i
  live : s.ms = none
  image : ImageLoaded initial.rip s.mem

theorem site_add (base : Address) (i j : Site) (n : Address)
    (next : BitVec.ofNat 64 offsets[i.val]! + n = BitVec.ofNat 64 offsets[j.val]!) :
    sitePC base i + n = sitePC base j := by
  simpa only [sitePC, BitVec.add_assoc] using congrArg (base + ·) next

theorem Cursor.instruction {initial s t : Cpu} {i : Site} (entry : SaveEntry initial)
    (start : Cursor initial i s) (effect : step (instructionAt i) s = t)
    (observation : observe s (instructionAt i) = e)
    (fixed : i.val ≠ 26 := by decide) :
    Replay initial.rip (continuation initial) s [e] t := by
  have inside : s.rip ≠ continuation initial := by
    intro eq
    have pos : (callerCode initial).Contains (sitePC initial.rip i) := by
      have within : ∀ off ∈ offsets, off < Image.x86_64.length := by decide +kernel
      unfold sitePC
      rw [getElem!_pos offsets i.val (show i.val < offsets.length from i.isLt)]
      exact offset_in entry.codeValid (within _ (List.getElem_mem i.isLt))
    exact entry.returnOutside ((start.pc.symm.trans eq) ▸ pos)
  have fetched := fetch_site initial.rip s i start.image start.pc fixed
  have run := Replay.next start.live inside fetched (.done (step (instructionAt i) s))
  rwa [effect, observation] at run

def popSite (n : Nat) : Site := ⟨72 + n % 7, by omega⟩
def popEvent (s : Cpu) (n : Nat) : Access :=
  ⟨sitePC s.rip (popSite n), if n < 4 then 2 else 1, some (spillAddress s (6 - n), 8), none⟩
def popTrace (s : Cpu) : Nat → List Access
  | 0 => []
  | n + 1 => popTrace s n ++ [popEvent s n]
def restoreRegs (s : Cpu) (r : Regs) (n : Nat) : Regs :=
  {r with
    r15 := if 1 ≤ n then s.regs.r15 else r.r15
    r14 := if 2 ≤ n then s.regs.r14 else r.r14
    r13 := if 3 ≤ n then s.regs.r13 else r.r13
    r12 := if 4 ≤ n then s.regs.r12 else r.r12
    rbp := if 5 ≤ n then s.regs.rbp else r.rbp
    rbx := if 6 ≤ n then s.regs.rbx else r.rbx}
def afterPop (initial adjusted : Cpu) (n : Nat) : Cpu :=
  let regs := restoreRegs initial adjusted.regs n
  {adjusted with
    regs := {regs with rsp := spillAddress initial (6 - n)}
    rip := sitePC initial.rip (popSite n)}

private theorem pop_inst (n : Nat) (fit : n < 6) :
    instructionAt (popSite n) = ⟨.pop .q (.reg (spillRegister (5 - n))), if n < 4 then 2 else 1⟩ ∧
    BitVec.ofNat 64 offsets[(popSite n).val]! + BitVec.ofNat 64 (if n < 4 then 2 else 1) =
      BitVec.ofNat 64 offsets[(popSite (n + 1)).val]! := by
  have isOne : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases isOne with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem pop_step {initial s : Cpu} (entry : SaveEntry initial)
    (live : s.ms = none) (image : ImageLoaded initial.rip s.mem)
    (saved : ∀ i < 6, s.mem.readSize .q (spillAddress initial (i+1)) = initial.regs.get (spillRegister i))
    (n : Nat) (fit : n < 6) :
    Replay initial.rip (continuation initial) (afterPop initial s n) [popEvent initial n]
      (afterPop initial s (n + 1)) := by
  let u := afterPop initial s n
  obtain ⟨instruction, next⟩ := pop_inst n fit
  have nextSP : u.regs.rsp + 8#64 = spillAddress initial (6 - (n + 1)) := by
    change spillAddress initial (6 - n) + 8#64 = _
    rw [← show 6 - (n + 1) + 1 = 6 - n by omega, ← spill_one_less, BitVec.sub_add_cancel]
  have readValue : u.mem.readSize .q u.regs.rsp = initial.regs.get (spillRegister (5 - n)) := by
    change s.mem.readSize .q (spillAddress initial (6 - n)) = _
    rw [← show 5 - n + 1 = 6 - n by omega]
    exact saved _ (by omega)
  have executed : step (instructionAt (popSite n)) u = afterPop initial s (n + 1) := by
    rw [instruction, pop_effect u _ _ live, readValue, nextSP]
    have nextPC := site_add initial.rip (popSite n) (popSite (n + 1))
      (BitVec.ofNat 64 (if n < 4 then 2 else 1)) next
    change (Cpu.setReg (Cpu.setReg u .q .rsp _) .q _ _).setRip
      (sitePC initial.rip (popSite n) + _) = _
    rw [nextPC]
    have splitN : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases splitN with h | h | h | h | h | h <;>
      simp [u, afterPop, h, restoreRegs, spillRegister, Cpu.setReg, Cpu.setRip, Regs.set, Regs.get, Value.writeView_q]
  have cursor : Cursor initial (popSite n) u := ⟨rfl, live, image⟩
  refine cursor.instruction entry executed ?_ (by unfold popSite; dsimp; omega)
  simp only [instruction, observe, Discv5.NodeAdd.X86_64.observe, popEvent]
  rfl

theorem pops {initial s : Cpu} (entry : SaveEntry initial)
    (live : s.ms = none) (image : ImageLoaded initial.rip s.mem)
    (saved : ∀ i < 6, s.mem.readSize .q (spillAddress initial (i+1)) = initial.regs.get (spillRegister i))
    (n : Nat) (fit : n ≤ 6) :
    Replay initial.rip (continuation initial) (afterPop initial s 0)
      (popTrace initial n) (afterPop initial s n) := by
  induction n with
  | zero => exact .done _
  | succ n ih => exact (ih (by omega)).append (pop_step entry live image saved n (by omega))

def finishState (initial adjusted : Cpu) : Cpu :=
  ((afterPop initial adjusted 6).setReg .q .rsp (initial.regs.rsp + 8#64)).setRip (continuation initial)

theorem finish_pops {initial s : Cpu} (entry : SaveEntry initial)
    (live : s.ms = none) (image : ImageLoaded initial.rip s.mem)
    (saved : ∀ i < 6, s.mem.readSize .q (spillAddress initial (i+1)) = initial.regs.get (spillRegister i))
    (canonicalReturn : canonical (continuation initial) = true)
    (link : s.mem.readSize .q initial.regs.rsp = continuation initial) :
    Replay initial.rip (continuation initial) (afterPop initial s 0)
      (popTrace initial 6 ++ [⟨sitePC initial.rip ⟨78, by decide⟩, 1,
        some (initial.regs.rsp, 8), none⟩]) (finishState initial s) := by
  let v := afterPop initial s 6
  have spV : v.regs.rsp = initial.regs.rsp := by
    change spillAddress initial 0 = _
    simp [spillAddress]
  have childLink : Discv5.Bucket.X86_64.continuation v = continuation initial := by
    change v.mem.readSize .q v.regs.rsp = _
    rw [spV]
    exact link
  have executed : step (instructionAt ⟨78, by decide⟩) v = finishState initial s := by
    change step ⟨.ret, 1⟩ v = _
    rw [return_effect v live (by rw [childLink]; exact canonicalReturn), childLink, spV]
    rfl
  have cursor : Cursor initial ⟨78, by decide⟩ v := ⟨rfl, live, image⟩
  have obs : observe v (instructionAt ⟨78, by decide⟩) =
      ⟨sitePC initial.rip ⟨78, by decide⟩, 1, some (initial.regs.rsp, 8), none⟩ := by
    change (⟨v.rip, 1, some (v.regs.rsp, 8), none⟩ : Access) = _
    rw [cursor.pc, spV]
  exact (pops entry live image saved 6 (by omega)).append (cursor.instruction entry executed obs)

theorem finish_registers (initial adjusted : Cpu) :
    (finishState initial adjusted).regs.rsp = initial.regs.rsp + 8#64 ∧
    (finishState initial adjusted).regs.rbx = initial.regs.rbx ∧
    (finishState initial adjusted).regs.rbp = initial.regs.rbp ∧
    (finishState initial adjusted).regs.r12 = initial.regs.r12 ∧
    (finishState initial adjusted).regs.r13 = initial.regs.r13 ∧
    (finishState initial adjusted).regs.r14 = initial.regs.r14 ∧
    (finishState initial adjusted).regs.r15 = initial.regs.r15 ∧
    (finishState initial adjusted).regs.rax = adjusted.regs.rax := by
  simp [finishState, afterPop, restoreRegs, Cpu.setReg, Cpu.setRip, Regs.set, Value.writeView_q]


def release (initial s : Cpu) : Cpu :=
  ((s.setFlags (Flags.add .q s.regs.rsp 8 s.flags)).setReg .q .rsp
    (s.regs.rsp + 8)).setRip (sitePC initial.rip 72)

def finishTrace (s : Cpu) : List Access :=
  ⟨sitePC s.rip 71,4,none,none⟩ :: (popTrace s 6 ++
    [⟨sitePC s.rip 78,1,some (s.regs.rsp,8),none⟩])

theorem finish {initial s : Cpu} (entry : SaveEntry initial) (cursor : Cursor initial 71 s)
    (sp : s.regs.rsp = (stack initial).base)
    (saved : ∀ i < 6, s.mem.readSize .q (spillAddress initial (i+1)) = initial.regs.get (spillRegister i))
    (canonicalReturn : canonical (continuation initial) = true)
    (link : s.mem.readSize .q initial.regs.rsp = continuation initial) :
    ∃ t, Replay initial.rip (continuation initial) s (finishTrace initial) t ∧
      t.rip = continuation initial ∧ t.regs.rsp = initial.regs.rsp + 8#64 ∧ t.ms = none ∧
      t.mem = s.mem ∧ t.regs.rax = s.regs.rax ∧ Nonvolatile initial t ∧
      platformState t = platformState s := by
  have adjust : step (instructionAt 71) s = release initial s := by
    change step ⟨.bin .add .q (.reg .rsp) (.imm 8),4⟩ s = _
    rw [immediate_add _ _ _ _ cursor.live]
    have pc : s.rip + 4#64 = sitePC initial.rip 72 :=
      cursor.pc.symm ▸ site_add initial.rip 71 72 4#64 (by decide)
    change ((s.setFlags _).setReg .q .rsp _).setRip (s.rip + 4#64) = _
    rw [pc]
    rfl
  have first := cursor.instruction entry adjust
    (show observe s (instructionAt 71) = ⟨sitePC initial.rip 71,4,none,none⟩ from
      congrArg (fun p => (⟨p,4,none,none⟩ : Access)) cursor.pc)
  let u := release initial s
  have rsp : u.regs.rsp = spillAddress initial 6 := by
    change s.regs.rsp + 8#64 = initial.regs.rsp - 48#64
    rw [sp]
    change initial.regs.rsp - 56#64 + 8#64 = _
    rw [show 56#64 = 48#64 + 8#64 by decide, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  have start : afterPop initial u 0 = u := by
    change {u with regs := {u.regs with rsp := spillAddress initial 6}} = _
    rw [← rsp]
  have last := finish_pops (s := u) entry cursor.live cursor.image saved canonicalReturn link
  rw [start] at last
  obtain ⟨sp',b,bp,a12,a13,a14,a15,ax⟩ := finish_registers initial u
  exact ⟨_, first.append last, rfl, sp', cursor.live, rfl, ax, ⟨b,bp,a12,a13,a14,a15⟩, rfl⟩

end Discv5.HandleMessage.X86_64
