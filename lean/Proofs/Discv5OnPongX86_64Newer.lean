import Proofs.Discv5OnPongX86_64Version
namespace Discv5.OnPong.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def staleNext (pos endAt : Address) : Site :=
  if decide (pos.toNat ≤ endAt.toNat) then 94 else 88

def staleState (base pos endAt : Address) (s : Cpu) :=
  {s with flags := Flags.sub .q pos endAt s.flags, rip := sitePC base (staleNext pos endAt)}

def staleTrace (base addr : Address) := [readEvent base 86 addr 8,event base 87]

theorem stale_run {initial s : Cpu} {addr pos endAt : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 86 s) (count : s.regs.rbp = pos)
    (location : s.regs.r12 + 112#64 = addr) (bound : s.mem.readSize .q addr = endAt)
    (valid : canonical (sitePC initial.rip 94) = true) :
    Replay initial.rip (continuation initial) s (staleTrace initial.rip addr) (staleState initial.rip pos endAt s) ∧
      Cursor initial (staleNext pos endAt) (staleState initial.rip pos endAt s) := by
  let t : Cpu := {s with flags := Flags.sub .q pos endAt s.flags, rip := sitePC initial.rip 87}
  have op : instructionAt 86 = ⟨.bin .cmp .q (.reg .rbp) (.mem {base := some .r12, disp := 112}),5⟩ := rfl
  have effect : step (instructionAt 86) s = t := by
    rw [op]
    simp [step, Cpu.stopped, cur.live, wellFormed2, Operand.isMem, Cpu.getReg, Cpu.readOperand,
      Cpu.readMem, Cpu.setFlags, Cpu.setRip, Ea.offset, Regs.get, location, bound, count,
      cur.pc, site_add _ 86 87 5#64 rfl, t]
  have obs : observe s (instructionAt 86) = readEvent initial.rip 86 addr 8 := by
    change (⟨s.rip, 5, some (({base := some .r12, disp := 112} : Ea).addr s (s.rip + 5#64), 8), none⟩ : Access) =
      ⟨sitePC initial.rip 86, 5, some (addr, 8), none⟩
    simp [Ea.addr,Ea.offset,Regs.get,location,cur.pc]
  have ct : Cursor initial 87 t := ⟨rfl,cur.live,cur.image⟩
  have test : Cc.be.eval t.flags = decide (pos.toNat ≤ endAt.toNat) := by
    change ((Flags.sub .q pos endAt s.flags).cf || (Flags.sub .q pos endAt s.flags).zf) = _
    rw [sub_zf]
    have carry : (Flags.sub .q pos endAt s.flags).cf = decide (pos.toNat < endAt.toNat) := by
      simp [Flags.sub,Flags.subCF,Value.uval,Value.trunc_q]
    rw [carry]
    by_cases h : pos = endAt
    · simp [h]
    have ne : pos.toNat ≠ endAt.toNat := fun e => h (BitVec.eq_of_toNat_eq e)
    by_cases low : pos.toNat < endAt.toNat
    · simp [low,Nat.le_of_lt low]
    · simp [h,low,show ¬ pos.toNat ≤ endAt.toNat by omega]
  have path := ct.selectAt (yes := 94) (no := 88) entry 2 .be (24) _ rfl test rfl rfl valid
  exact ⟨(cur.instruction entry effect obs).append path.1,path.2⟩

end Discv5.OnPong.X86_64
