import Proofs.Discv5PacketEncodeX86_64Save
import Models.Discv5NodeAddX86_64Contract

set_option maxRecDepth 24000
set_option maxHeartbeats 2300000

namespace Discv5.PacketEncode.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (pop_effect return_effect immediate_add offset_in)
open Discv5.NodeAdd.X86_64 (continuation spillRegister spillAddress spill_one_less
  Nonvolatile platformState)

variable {targets : Children} {calls : CallWords}

theorem site_add (base : Address) (i j : Site) (n : Address)
    (next : BitVec.ofNat 64 offsets[i.val]! + n = BitVec.ofNat 64 offsets[j.val]!) :
    sitePC base i + n = sitePC base j := by
  simpa only [sitePC, BitVec.add_assoc] using congrArg (base + ·) next

def popSite (n : Nat) : Site := ⟨148 + n % 7, by omega⟩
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

def popOp (n : Nat) : Instr := ⟨.pop .q (.reg (spillRegister (5 - n))), if n < 4 then 2 else 1⟩

def popTrace (initial s : Cpu) : Nat → List (Cpu × Instr)
  | 0 => []
  | n + 1 => popTrace initial s n ++ [(afterPop initial s n,popOp n)]

private theorem pop_inst (base : Val) (targets : Children) (n : Nat) (fit : n < 6) :
    (instructions base targets)[(popSite n).val]! = ⟨.pop .q (.reg (spillRegister (5 - n))), if n < 4 then 2 else 1⟩ ∧
    BitVec.ofNat 64 offsets[(popSite n).val]! + BitVec.ofNat 64 (if n < 4 then 2 else 1) =
      BitVec.ofNat 64 offsets[(popSite (n + 1)).val]! := by
  have isOne : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases isOne with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl,rfl⟩

theorem pop_step {initial s : Cpu} (entry : SaveEntry targets calls initial)
    (live : s.ms = none) (image : ImageLoaded initial.rip calls s.mem)
    (saved : ∀ i < 6, s.mem.readSize .q (spillAddress initial (i+1)) = initial.regs.get (spillRegister i))
    (n : Nat) (fit : n < 6) :
    Path initial.rip (afterPop initial s n) [(afterPop initial s n,popOp n)]
      (afterPop initial s (n + 1)) := by
  let u := afterPop initial s n
  obtain ⟨instruction, next⟩ := pop_inst initial.rip targets n fit
  have nextSP : u.regs.rsp + 8#64 = spillAddress initial (6 - (n + 1)) := by
    change spillAddress initial (6 - n) + 8#64 = _
    rw [← show 6 - (n + 1) + 1 = 6 - n by omega, ← spill_one_less, BitVec.sub_add_cancel]
  have readValue : u.mem.readSize .q u.regs.rsp = initial.regs.get (spillRegister (5 - n)) := by
    change s.mem.readSize .q (spillAddress initial (6 - n)) = _
    rw [← show 5 - n + 1 = 6 - n by omega]
    exact saved _ (by omega)
  have executed : step (popOp n) u = afterPop initial s (n + 1) := by
    rw [popOp, pop_effect u _ _ live, readValue, nextSP]
    have nextPC := site_add initial.rip (popSite n) (popSite (n + 1))
      (BitVec.ofNat 64 (if n < 4 then 2 else 1)) next
    change (Cpu.setReg (Cpu.setReg u .q .rsp _) .q _ _).setRip
      (sitePC initial.rip (popSite n) + _) = _
    rw [nextPC]
    have splitN : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases splitN with h | h | h | h | h | h <;>
      simp [u, afterPop, h, restoreRegs, spillRegister, Cpu.setReg, Cpu.setRip, Regs.set, Regs.get, Value.writeView_q]
  have cursor : Cursor initial.rip calls (popSite n) u := ⟨live,rfl,image⟩
  exact cursor.more entry.relocations instruction executed (.done _)

theorem pops {initial s : Cpu} (entry : SaveEntry targets calls initial)
    (live : s.ms = none) (image : ImageLoaded initial.rip calls s.mem)
    (saved : ∀ i < 6, s.mem.readSize .q (spillAddress initial (i+1)) = initial.regs.get (spillRegister i))
    (n : Nat) (fit : n ≤ 6) :
    Path initial.rip (afterPop initial s 0)
      (popTrace initial s n) (afterPop initial s n) := by
  induction n with
  | zero => exact .done _
  | succ n ih => exact (ih (by omega)).append (pop_step entry live image saved n (by omega))

def finishState (initial adjusted : Cpu) : Cpu :=
  ((afterPop initial adjusted 6).setReg .q .rsp (initial.regs.rsp + 8#64)).setRip (continuation initial)

theorem finish_pops {initial s : Cpu} (entry : SaveEntry targets calls initial)
    (live : s.ms = none) (image : ImageLoaded initial.rip calls s.mem)
    (saved : ∀ i < 6, s.mem.readSize .q (spillAddress initial (i+1)) = initial.regs.get (spillRegister i))
    (canonicalReturn : canonical (continuation initial) = true)
    (link : s.mem.readSize .q initial.regs.rsp = continuation initial) :
    Path initial.rip (afterPop initial s 0)
      (popTrace initial s 6 ++ [(afterPop initial s 6,⟨.ret,1⟩)]) (finishState initial s) := by
  let v := afterPop initial s 6
  have spV : v.regs.rsp = initial.regs.rsp := by
    change spillAddress initial 0 = _
    simp [spillAddress]
  have childLink : Discv5.Bucket.X86_64.continuation v = continuation initial := by
    change v.mem.readSize .q v.regs.rsp = _
    rw [spV]
    exact link
  have executed : step ⟨.ret,1⟩ v = finishState initial s := by
    rw [return_effect v live (by rw [childLink]; exact canonicalReturn), childLink, spV]
    rfl
  have cursor : Cursor initial.rip calls 154 v := ⟨live,rfl,image⟩
  exact (pops entry live image saved 6 (by omega)).append
    (cursor.more entry.relocations rfl executed (.done _))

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
  ((s.setFlags (Flags.add .q s.regs.rsp 2376 s.flags)).setReg .q .rsp
    (s.regs.rsp + 2376)).setRip (sitePC initial.rip 148)

def finishTrace (initial s : Cpu) : List (Cpu × Instr) :=
  let u := release initial s
  (s,⟨.bin .add .q (.reg .rsp) (.imm 2376),7⟩) ::
    (popTrace initial u 6 ++ [(afterPop initial u 6,⟨.ret,1⟩)])

private theorem release_state (initial s : Cpu) :
    (release initial s).ms = s.ms ∧ (release initial s).mem = s.mem ∧
    (release initial s).regs.rax = s.regs.rax ∧ platformState (release initial s) = platformState s :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem restored_state (initial u : Cpu) :
    let t := finishState initial u
    t.rip = continuation initial ∧ t.regs.rsp = initial.regs.rsp + 8#64 ∧ t.ms = u.ms ∧
    t.mem = u.mem ∧ t.regs.rax = u.regs.rax ∧ Nonvolatile initial t ∧ platformState t = platformState u := by
  obtain ⟨sp',b,bp,a12,a13,a14,a15,ax⟩ := finish_registers initial u
  exact ⟨rfl,sp',rfl,rfl,ax,⟨b,bp,a12,a13,a14,a15⟩,rfl⟩

theorem finish {initial s : Cpu} (entry : SaveEntry targets calls initial)
    (cursor : Cursor initial.rip calls 147 s)
    (sp : s.regs.rsp = (stack initial).base)
    (saved : ∀ i < 6, s.mem.readSize .q (spillAddress initial (i+1)) = initial.regs.get (spillRegister i))
    (canonicalReturn : canonical (continuation initial) = true)
    (link : s.mem.readSize .q initial.regs.rsp = continuation initial) :
    let t := finishState initial (release initial s)
    Path initial.rip s (finishTrace initial s) t ∧
      t.rip = continuation initial ∧ t.regs.rsp = initial.regs.rsp + 8#64 ∧ t.ms = none ∧
      t.mem = s.mem ∧ t.regs.rax = s.regs.rax ∧ Nonvolatile initial t ∧
      platformState t = platformState s := by
  have adjust : step ⟨.bin .add .q (.reg .rsp) (.imm 2376),7⟩ s = release initial s := by
    rw [immediate_add _ _ _ _ cursor.live]
    have pc : s.rip + 7#64 = sitePC initial.rip 148 :=
      cursor.pc.symm ▸ site_add initial.rip 147 148 7#64 rfl
    change ((s.setFlags _).setReg .q .rsp _).setRip (s.rip + 7#64) = _
    rw [pc]
    rfl
  let u := release initial s
  have rsp : u.regs.rsp = spillAddress initial 6 := by
    change s.regs.rsp + 2376#64 = initial.regs.rsp - 48#64
    rw [sp]
    change initial.regs.rsp - 2424#64 + 2376#64 = _
    rw [show 2424#64 = 48#64 + 2376#64 by decide, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  have start : afterPop initial u 0 = u := by
    change {u with regs := {u.regs with rsp := spillAddress initial 6}} = _
    rw [← rsp]
  have last := finish_pops (s := u) entry cursor.live cursor.image saved canonicalReturn link
  rw [start] at last
  have path := cursor.more entry.relocations rfl adjust last
  obtain ⟨pc,ptr,live,mem,value,keep,platform⟩ := restored_state initial u
  obtain ⟨run,unchanged,result,same⟩ := release_state initial s
  exact ⟨path,pc,ptr,live.trans (run.trans cursor.live),mem.trans unchanged,
    value.trans result,keep,platform.trans same⟩

end Discv5.PacketEncode.X86_64
