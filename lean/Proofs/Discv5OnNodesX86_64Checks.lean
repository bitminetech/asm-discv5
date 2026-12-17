import Proofs.Discv5OnNodesX86_64Scale
namespace Discv5.OnNodes.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.ChallengeFind.X86_64 (relative)

def forLookupJump (v : BitVec 8) := !(v == 1#8)
def forLookupTarget (v : BitVec 8) : Site := if forLookupJump v then 46 else 40

private theorem forLookupTest : ∀ v : BitVec 8,
    ((v.setWidth 64 - 1#64) &&& 255#64 &&& 255#64 == 0#64) = (v == 1#8) := by
  decide +kernel

def forLookupTrace (base slot : Address) := [readEvent base 38 (slot+126) 1,event base 39]

def forLookupState (base : Address) (v : BitVec 8) (s : Cpu) :=
  {s with flags := Flags.sub .b (v.setWidth 64) 1 s.flags, rip := sitePC base (forLookupTarget v)}

theorem forLookup_run {initial s : Cpu} {slot : Address} {v : BitVec 8} (entry : SaveEntry initial)
    (cur : Cursor initial 38 s) (arg : s.regs.rbx = slot) (word : s.mem.read (slot+126) = v)
    (valid : canonical (sitePC initial.rip 46) = true) :
    Replay initial.rip (continuation initial) s (forLookupTrace initial.rip slot) (forLookupState initial.rip v s) ∧
      Cursor initial (forLookupTarget v) (forLookupState initial.rip v s) := by
  let t : Cpu := {s with flags := Flags.sub .b (v.setWidth 64) 1 s.flags, rip := sitePC initial.rip 39}
  have op : instructionAt 38 = ⟨.bin .cmp .b (.mem (relative .rbx 126)) (.imm 1),4⟩ := rfl
  have addr : s.regs.get .rbx = slot := arg
  have value : s.mem.readSize .b (slot+126) = v.setWidth 64 := by
    change ((0#64 <<< 8) ||| (s.mem.read (slot+126)).setWidth 64) = _
    rw [word]
    simp
  have effect : step (instructionAt 38) s = t := by
    rw [op, step_cmp_mem_imm .b _ 1 cur.live rfl, relative_addr,addr,value,cur.pc,site_add _ 38 39 _ rfl]
    rfl
  have obs : observe s (instructionAt 38) = readEvent initial.rip 38 (slot+126) 1 := by
    unfold readEvent
    rw [op]
    simp only [observe, Discv5.NodeAdd.X86_64.observe, relative_addr,addr,cur.pc,Size.bytes]
  have a := cur.instruction entry effect obs
  have ct : Cursor initial 39 t := ⟨rfl,cur.live,cur.image⟩
  have z : t.flags.zf = (v == 1#8) := forLookupTest v
  have pick : Cc.ne.eval t.flags = forLookupJump v := congrArg Bool.not z
  have path := ct.selectAt (yes := 46) (no := 40) entry 2 .ne 32 (forLookupJump v) rfl pick rfl rfl valid
  exact ⟨a.append path.1,path.2⟩

def itemsNext (pos endAt : Address) : Site :=
  if decide (endAt.toNat ≤ pos.toNat) then 66 else 57

def itemsState (base pos endAt : Address) (s : Cpu) :=
  {s with flags := Flags.sub .q pos endAt s.flags, rip := sitePC base (itemsNext pos endAt)}

def itemsTrace (base : Address) := [event base 55,event base 56]

theorem items_run {initial s : Cpu} {pos endAt : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 55 s) (count : s.regs.rbp = pos) (bound : s.regs.r12 = endAt)
    (valid : canonical (sitePC initial.rip 66) = true) :
    Replay initial.rip (continuation initial) s (itemsTrace initial.rip) (itemsState initial.rip pos endAt s) ∧
      Cursor initial (itemsNext pos endAt) (itemsState initial.rip pos endAt s) := by
  let t : Cpu := {s with flags := Flags.sub .q pos endAt s.flags, rip := sitePC initial.rip 56}
  have op : instructionAt 55 = ⟨.bin .cmp .q (.reg .rbp) (.reg .r12),3⟩ := rfl
  have effect : step (instructionAt 55) s = t := by
    rw [op,step_cmp_reg_reg .q .rbp .r12 cur.live,cur.pc,site_add _ 55 56 _ rfl]
    simp [t,Cpu.getReg,Regs.get,count,bound,Value.trunc_q]
  have obs : observe s (instructionAt 55) = event initial.rip 55 :=
    congrArg (fun p => (⟨p,3,none,none⟩ : Access)) cur.pc
  have ct : Cursor initial 56 t := ⟨rfl,cur.live,cur.image⟩
  have test : Cc.ae.eval t.flags = decide (endAt.toNat ≤ pos.toNat) := by
    change (!(Flags.sub .q pos endAt s.flags).cf) = _
    simp [Flags.sub,Flags.subCF,Value.uval,Value.trunc_q]
    by_cases h : pos.toNat < endAt.toNat
    · simp [h,Nat.not_le_of_gt h]
    · simp [h,Nat.le_of_not_gt h]
  have path := ct.selectAt (yes := 66) (no := 57) entry 2 .ae (30) _ rfl test rfl rfl valid
  exact ⟨(cur.instruction entry effect obs).append path.1,path.2⟩

end Discv5.OnNodes.X86_64
