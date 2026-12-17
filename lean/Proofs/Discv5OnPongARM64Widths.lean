import Proofs.Discv5OnPongARM64Pieces
namespace Discv5.OnPong.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.Model.Closer.ARM64 (compareFlags compare_zero compare_carry)

def ipv4Next (pos : Address) : Site :=
  if ((decide (pos = 4#64))) then 41 else 39

def ipv4State (base pos : Address) (s : State) :=
  (s.setPState (compareFlags pos 4)).setPC (sitePC base (ipv4Next pos))

def ipv4Trace (base : Address) := [mark base 37,mark base 38]

theorem ipv4_run {initial s : State} {pos : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 37 s) (count : s.readReg64 (.gpr 24) = pos) :
    Replay initial.pc (continuation initial) s (ipv4Trace initial.pc) (ipv4State initial.pc pos s) ∧
      Cursor initial (ipv4Next pos) (ipv4State initial.pc pos s) := by
  let t := (s.setPState (compareFlags pos 4)).setPC (sitePC initial.pc 38)
  have effect : (program initial.pc).evalInst instructions[37]! s = t := by
    change (s.setPState (compareFlags (s.readReg64 (.gpr 24)) 4)).setPC (s.pc + 4#64) = _
    rw [count,cur.pc,site_edge _ 37 38 _ rfl]
  have cmp := retire_at (current := s) entry 37 cur.image cur.live cur.pc effect
  rw [show observe s instructions[(37 : Site).val]! = mark initial.pc 37 from
    congrArg (fun p => (⟨p,none,none⟩ : Access)) cur.pc] at cmp
  have jump : (program initial.pc).evalInst instructions[38]! t = ipv4State initial.pc pos s := by
    change (if (compareFlags pos 4).z then t.setPC (sitePC initial.pc 38 + 12)
      else t.setPC (sitePC initial.pc 38 + 4#64)) = _
    rw [compare_zero,site_edge _ 38 41 _ rfl,site_edge _ 38 39 _ rfl]
    change (if ((decide (pos = 4#64))) then t.setPC _ else t.setPC _) = _
    unfold ipv4State ipv4Next
    split <;> rfl
  have branch := retire_at (current := t) entry 38 cur.image cur.live rfl jump
  exact ⟨cmp.append branch,rfl,cur.live,cur.image⟩


def ipv6Next (pos : Address) : Site :=
  if (!(decide (pos = 16#64))) then 74 else 41

def ipv6State (base pos : Address) (s : State) :=
  (s.setPState (compareFlags pos 16)).setPC (sitePC base (ipv6Next pos))

def ipv6Trace (base : Address) := [mark base 39,mark base 40]

theorem ipv6_run {initial s : State} {pos : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 39 s) (count : s.readReg64 (.gpr 24) = pos) :
    Replay initial.pc (continuation initial) s (ipv6Trace initial.pc) (ipv6State initial.pc pos s) ∧
      Cursor initial (ipv6Next pos) (ipv6State initial.pc pos s) := by
  let t := (s.setPState (compareFlags pos 16)).setPC (sitePC initial.pc 40)
  have effect : (program initial.pc).evalInst instructions[39]! s = t := by
    change (s.setPState (compareFlags (s.readReg64 (.gpr 24)) 16)).setPC (s.pc + 4#64) = _
    rw [count,cur.pc,site_edge _ 39 40 _ rfl]
  have cmp := retire_at (current := s) entry 39 cur.image cur.live cur.pc effect
  rw [show observe s instructions[(39 : Site).val]! = mark initial.pc 39 from
    congrArg (fun p => (⟨p,none,none⟩ : Access)) cur.pc] at cmp
  have jump : (program initial.pc).evalInst instructions[40]! t = ipv6State initial.pc pos s := by
    change (if !(compareFlags pos 16).z then t.setPC (sitePC initial.pc 40 + 136)
      else t.setPC (sitePC initial.pc 40 + 4#64)) = _
    rw [compare_zero,site_edge _ 40 74 _ rfl,site_edge _ 40 41 _ rfl]
    change (if (!(decide (pos = 16#64))) then t.setPC _ else t.setPC _) = _
    unfold ipv6State ipv6Next
    split <;> rfl
  have branch := retire_at (current := t) entry 40 cur.image cur.live rfl jump
  exact ⟨cmp.append branch,rfl,cur.live,cur.image⟩


def badPortNext (pos : Address) : Site :=
  if decide (65536 ≤ pos.toNat) then 74 else 51

def badPortState (base pos : Address) (s : State) :=
  (s.setPState (compareFlags pos 65536)).setPC (sitePC base (badPortNext pos))

def badPortTrace (base : Address) := [mark base 49,mark base 50]

theorem badPort_run {initial s : State} {pos : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 49 s) (count : s.readReg64 (.gpr 25) = pos) :
    Replay initial.pc (continuation initial) s (badPortTrace initial.pc) (badPortState initial.pc pos s) ∧
      Cursor initial (badPortNext pos) (badPortState initial.pc pos s) := by
  let t := (s.setPState (compareFlags pos 65536)).setPC (sitePC initial.pc 50)
  have effect : (program initial.pc).evalInst instructions[49]! s = t := by
    change (s.setPState (compareFlags (s.readReg64 (.gpr 25)) 65536)).setPC (s.pc + 4#64) = _
    rw [count,cur.pc,site_edge _ 49 50 _ rfl]
  have cmp := retire_at (current := s) entry 49 cur.image cur.live cur.pc effect
  rw [show observe s instructions[(49 : Site).val]! = mark initial.pc 49 from
    congrArg (fun p => (⟨p,none,none⟩ : Access)) cur.pc] at cmp
  have jump : (program initial.pc).evalInst instructions[50]! t = badPortState initial.pc pos s := by
    change (if (compareFlags pos 65536).c then t.setPC (sitePC initial.pc 50 + 96)
      else t.setPC (sitePC initial.pc 50 + 4#64)) = _
    rw [compare_carry,site_edge _ 50 74 _ rfl,site_edge _ 50 51 _ rfl]
    change (if decide (65536 ≤ pos.toNat) then t.setPC _ else t.setPC _) = _
    unfold badPortState badPortNext
    split <;> rfl
  have branch := retire_at (current := t) entry 50 cur.image cur.live rfl jump
  exact ⟨cmp.append branch,rfl,cur.live,cur.image⟩

end Discv5.OnPong.ARM64
