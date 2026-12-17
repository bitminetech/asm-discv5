import Proofs.Discv5OnPongX86_64Pieces
namespace Discv5.OnPong.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def ipv4Next (pos : Address) : Site :=
  if (pos == 4#64) then 42 else 40

def ipv4State (base pos : Address) (s : Cpu) :=
  {s with flags := Flags.sub .q pos 4 s.flags, rip := sitePC base (ipv4Next pos)}

def ipv4Trace (base : Address) := [event base 38,event base 39]

theorem ipv4_run {initial s : Cpu} {pos : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 38 s) (count : s.regs.r14 = pos)
    (valid : canonical (sitePC initial.rip 42) = true) :
    Replay initial.rip (continuation initial) s (ipv4Trace initial.rip) (ipv4State initial.rip pos s) ∧
      Cursor initial (ipv4Next pos) (ipv4State initial.rip pos s) := by
  let t : Cpu := {s with flags := Flags.sub .q pos 4 s.flags, rip := sitePC initial.rip 39}
  have op : instructionAt 38 = ⟨.bin .cmp .q (.reg .r14) (.imm 4),4⟩ := rfl
  have effect : step (instructionAt 38) s = t := by
    rw [op,step_cmp_reg_imm .q .r14 4 cur.live,cur.pc,site_add _ 38 39 _ rfl]
    simp [t,Cpu.getReg,Regs.get,count,Value.trunc_q]
  have obs : observe s (instructionAt 38) = event initial.rip 38 :=
    congrArg (fun p => (⟨p,4,none,none⟩ : Access)) cur.pc
  have ct : Cursor initial 39 t := ⟨rfl,cur.live,cur.image⟩
  have test : Cc.e.eval t.flags = (pos == 4#64) := (sub_zf pos 4 s.flags)
  have path := ct.selectAt (yes := 42) (no := 40) entry 2 .e 10 _ rfl test rfl rfl valid
  exact ⟨(cur.instruction entry effect obs).append path.1,path.2⟩


def ipv6Next (pos : Address) : Site :=
  if !(pos == 16#64) then 76 else 42

def ipv6State (base pos : Address) (s : Cpu) :=
  {s with flags := Flags.sub .q pos 16 s.flags, rip := sitePC base (ipv6Next pos)}

def ipv6Trace (base : Address) := [event base 40,event base 41]

theorem ipv6_run {initial s : Cpu} {pos : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 40 s) (count : s.regs.r14 = pos)
    (valid : canonical (sitePC initial.rip 76) = true) :
    Replay initial.rip (continuation initial) s (ipv6Trace initial.rip) (ipv6State initial.rip pos s) ∧
      Cursor initial (ipv6Next pos) (ipv6State initial.rip pos s) := by
  let t : Cpu := {s with flags := Flags.sub .q pos 16 s.flags, rip := sitePC initial.rip 41}
  have op : instructionAt 40 = ⟨.bin .cmp .q (.reg .r14) (.imm 16),4⟩ := rfl
  have effect : step (instructionAt 40) s = t := by
    rw [op,step_cmp_reg_imm .q .r14 16 cur.live,cur.pc,site_add _ 40 41 _ rfl]
    simp [t,Cpu.getReg,Regs.get,count,Value.trunc_q]
  have obs : observe s (instructionAt 40) = event initial.rip 40 :=
    congrArg (fun p => (⟨p,4,none,none⟩ : Access)) cur.pc
  have ct : Cursor initial 41 t := ⟨rfl,cur.live,cur.image⟩
  have test : Cc.ne.eval t.flags = !(pos == 16#64) := congrArg Bool.not (sub_zf pos 16 s.flags)
  have path := ct.selectAt (yes := 76) (no := 42) entry 6 .ne 146 _ rfl test rfl rfl valid
  exact ⟨(cur.instruction entry effect obs).append path.1,path.2⟩


def badPortNext (pos : Address) : Site :=
  if decide (65536 ≤ pos.toNat) then 76 else 52

def badPortState (base pos : Address) (s : Cpu) :=
  {s with flags := Flags.sub .q pos 65536 s.flags, rip := sitePC base (badPortNext pos)}

def badPortTrace (base : Address) := [event base 50,event base 51]

theorem badPort_run {initial s : Cpu} {pos : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 50 s) (count : s.regs.rax = pos)
    (valid : canonical (sitePC initial.rip 76) = true) :
    Replay initial.rip (continuation initial) s (badPortTrace initial.rip) (badPortState initial.rip pos s) ∧
      Cursor initial (badPortNext pos) (badPortState initial.rip pos s) := by
  let t : Cpu := {s with flags := Flags.sub .q pos 65536 s.flags, rip := sitePC initial.rip 51}
  have op : instructionAt 50 = ⟨.bin .cmp .q (.reg .rax) (.imm 65536),6⟩ := rfl
  have effect : step (instructionAt 50) s = t := by
    rw [op,step_cmp_reg_imm .q .rax 65536 cur.live,cur.pc,site_add _ 50 51 _ rfl]
    simp [t,Cpu.getReg,Regs.get,count,Value.trunc_q]
  have obs : observe s (instructionAt 50) = event initial.rip 50 :=
    congrArg (fun p => (⟨p,6,none,none⟩ : Access)) cur.pc
  have ct : Cursor initial 51 t := ⟨rfl,cur.live,cur.image⟩
  have test : Cc.ae.eval t.flags = decide (65536 ≤ pos.toNat) := by
    change (!(Flags.sub .q pos 65536 s.flags).cf) = _
    simp [Flags.sub,Flags.subCF,Value.uval,Value.trunc_q]
    by_cases h : pos.toNat < 65536
    · simp [h,Nat.not_le_of_gt h]
    · simp [h,Nat.le_of_not_gt h]
  have path := ct.selectAt (yes := 76) (no := 52) entry 2 .ae 109 _ rfl test rfl rfl valid
  exact ⟨(cur.instruction entry effect obs).append path.1,path.2⟩

end Discv5.OnPong.X86_64
