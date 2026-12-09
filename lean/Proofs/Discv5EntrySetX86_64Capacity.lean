import Proofs.Discv5EntrySetX86_64TableStep

namespace Discv5.EntrySet.X86_64
open X86 Discv5.Baseline

set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

def capacitySite (append : Bool) : Site := if append then 37 else 40
def capacityBranch (append : Bool) : Site := if append then 38 else 41
def capacityResume (append : Bool) : Site := if append then 39 else 42
def capacityDisplacement (append : Bool) : Address := if append then 142#64 else 129#64

def capacityChoice (base : Address) (s : Cpu) (append : Bool) : Cpu :=
  let count := s.mem.readSize .q s.regs.rsp
  let destination := sitePC base (if 16#64 ≤ count then 72 else capacityResume append)
  {s with flags := Flags.sub .q count 16#64 s.flags, rip := destination}

private theorem capacity_opcode (append : Bool) :
    instructionAt (capacitySite append) = ⟨.bin .cmp .q (.mem {base := some .rsp}) (.imm 16),5⟩ ∧
    instructionAt (capacityBranch append) = ⟨.jcc .ae (capacityDisplacement append),6⟩ := by
  cases append <;> exact ⟨rfl,rfl⟩

theorem capacity_check {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (append : Bool) (cursor : Cursor initial.rip (capacitySite append) s) :
    Replay initial.rip (continuation initial) s
      [.caller ⟨sitePC initial.rip (capacitySite append),5,some (s.regs.rsp,8),none⟩,
        marked initial.rip (capacityBranch append)] (capacityChoice initial.rip s append) := by
  let base := initial.rip
  let ct := s.mem.readSize .q s.regs.rsp
  let u := {s with flags := Flags.sub .q ct 16#64 s.flags, rip := sitePC base (capacityBranch append)}
  have eq := capacity_opcode append
  have next : BitVec.ofNat 64 offsets[(capacitySite append).val]!+5#64 =
      BitVec.ofNat 64 offsets[(capacityBranch append).val]! := by cases append <;> decide
  have first : Replay base (continuation initial) s
      [.caller ⟨sitePC base (capacitySite append),5,some (s.regs.rsp,8),none⟩] u := by
    apply retire_at entry cursor
    · rw [eq.1, step_cmp_mem_imm .q _ 16 cursor.live rfl, cursor.pc, site_add _ _ _ _ next]
      simp [u,base,ct,Ea.addr,Ea.offset,Regs.get,Value.trunc,Size.mask]
    · rw [eq.1]
      change (⟨s.rip,5,some (s.regs.rsp+0#64+0#64,8),none⟩ : Access) = _
      simp only [base,cursor.pc,BitVec.add_zero]
  have mid : Cursor base (capacityBranch append) u := ⟨cursor.loaded,cursor.live,rfl⟩
  have test : Cc.ae.eval u.flags = decide (16#64 ≤ ct) := unsigned_at_least _ _ _
  by_cases room : 16#64 ≤ ct
  · have full : BitVec.ofNat 64 offsets[(capacityBranch append).val]!+6#64+capacityDisplacement append =
        BitVec.ofNat 64 offsets[(72 : Site).val]! := by cases append <;> decide
    have stop := branch_at (j:=72) entry mid .ae (capacityDisplacement append) 6 true eq.2
      (test.trans (decide_eq_true_eq.mpr room)) full
    change Replay base (continuation initial) s _ (u.setRip (sitePC base (if 16#64 ≤ ct then 72 else capacityResume append)))
    rw [if_pos room]
    exact first.append stop
  · have spot : BitVec.ofNat 64 offsets[(capacityBranch append).val]!+6#64+0#64 =
        BitVec.ofNat 64 offsets[(capacityResume append).val]! := by cases append <;> decide
    have branch := branch_at (j:=capacityResume append) entry mid .ae (capacityDisplacement append) 6 false eq.2
      (test.trans (decide_eq_false_iff_not.mpr room)) spot
    change Replay base (continuation initial) s _ (u.setRip (sitePC base (if 16#64 ≤ ct then 72 else capacityResume append)))
    rw [if_neg room]
    exact first.append branch

end Discv5.EntrySet.X86_64
