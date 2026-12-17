import Proofs.Discv5TimersARM64ByteSteps
namespace Discv5.Timers.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.Model.Closer.ARM64 (compareFlags compare_carry compare_zero)

def forPeerJump (v : BitVec 8) := !(v == 1#8)
def forPeerTarget (v : BitVec 8) : Site := if forPeerJump v then 51 else 41
def forPeerTrace (base : Address) : List Access := [mark base 39,mark base 40]

def forPeerFlags (v : BitVec 8) := (AddWithCarry32 (v.zeroExtend 32) (~~~1#32) true).2

private theorem forPeerTest : ∀ v : BitVec 8, (!(forPeerFlags v).z) = forPeerJump v := by
  decide +kernel

def forPeerState (base : Address) (v : BitVec 8) (s : State) :=
  (s.setPState (forPeerFlags v)).setPC (sitePC base (forPeerTarget v))

theorem forPeer_run {initial s : State} {v : BitVec 8} (entry : SaveEntry initial)
    (cur : Cursor initial 39 s) (arg : s.readReg64 (.gpr 9) = v.zeroExtend 64) :
    Replay initial.pc (continuation initial) s (forPeerTrace initial.pc) (forPeerState initial.pc v s) ∧
      Cursor initial (forPeerTarget v) (forPeerState initial.pc v s) := by
  let u := (s.setPState (forPeerFlags v)).setPC (sitePC initial.pc 40)
  have cmp : (program initial.pc).evalInst instructions[39]! s = u := by
    change (s.setPState (AddWithCarry32 ((((s.readReg64 (.gpr 9)).setWidth 32).setWidth 64).setWidth 32)
      (~~~1#32) true).2).setPC (s.pc + 4#64) = _
    rw [cur.pc,arg,site_edge _ 39 40 _ rfl]
    simp [u,forPeerFlags,BitVec.zeroExtend,BitVec.setWidth_setWidth]
  have first := retire_at entry 39 cur.image cur.live cur.pc cmp
  change Replay _ _ _ [⟨s.pc,none,none⟩] _ at first
  rw [cur.pc] at first
  have test : (!u.pstate.z) = forPeerJump v := forPeerTest v
  have jump : (program initial.pc).evalInst instructions[40]! u = forPeerState initial.pc v s := by
    change (if !u.pstate.z then u.setPC (sitePC initial.pc 40 + 44)
      else u.setPC (sitePC initial.pc 40 + 4#64)) = u.setPC (sitePC initial.pc (forPeerTarget v))
    rw [test,site_edge _ 40 51 _ rfl,site_edge _ 40 41 _ rfl,forPeerTarget]
    split <;> rfl
  have path := retire_at (current := u) entry 40 cur.image cur.live rfl jump
  exact ⟨first.append path,rfl,cur.live,cur.image⟩

def noEarlierNext (pos endAt : Address) : Site :=
  if decide (endAt.toNat ≤ pos.toNat) then 51 else 50

def noEarlierState (base pos endAt : Address) (s : State) :=
  (s.setPState (compareFlags pos endAt)).setPC (sitePC base (noEarlierNext pos endAt))

def noEarlierTrace (base : Address) := [mark base 48,mark base 49]

theorem noEarlier_run {initial s : State} {pos endAt : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 48 s) (count : s.readReg64 (.gpr 9) = pos)
    (bound : s.readReg64 (.gpr 10) = endAt) :
    Replay initial.pc (continuation initial) s (noEarlierTrace initial.pc) (noEarlierState initial.pc pos endAt s) ∧
      Cursor initial (noEarlierNext pos endAt) (noEarlierState initial.pc pos endAt s) := by
  let t := (s.setPState (compareFlags pos endAt)).setPC (sitePC initial.pc 49)
  have effect : (program initial.pc).evalInst instructions[48]! s = t := by
    change (s.setPState (compareFlags (s.readReg64 (.gpr 9)) (s.readReg64 (.gpr 10) <<< (0 : Nat)))).setPC (s.pc + 4#64) = _
    rw [count,bound,BitVec.shiftLeft_zero,cur.pc,site_edge _ 48 49 _ rfl]
  have cmp := retire_at (current := s) entry 48 cur.image cur.live cur.pc effect
  rw [show observe s instructions[(48 : Site).val]! = mark initial.pc 48 from
    congrArg (fun p => (⟨p,none,none⟩ : Access)) cur.pc] at cmp
  have jump : (program initial.pc).evalInst instructions[49]! t = noEarlierState initial.pc pos endAt s := by
    change (if (compareFlags pos endAt).c then t.setPC (sitePC initial.pc 49 + (8))
      else t.setPC (sitePC initial.pc 49 + 4#64)) = _
    rw [compare_carry,site_edge _ 49 51 _ rfl,site_edge _ 49 50 _ rfl]
    change (if decide (endAt.toNat ≤ pos.toNat) then t.setPC _ else t.setPC _) = _
    unfold noEarlierState noEarlierNext
    split <;> rfl
  have branch := retire_at (current := t) entry 49 cur.image cur.live rfl jump
  exact ⟨cmp.append branch,rfl,cur.live,cur.image⟩

end Discv5.Timers.ARM64
