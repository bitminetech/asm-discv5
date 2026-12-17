import Proofs.Discv5OnNodesARM64Scale
namespace Discv5.OnNodes.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.Model.Closer.ARM64 (compareFlags compare_carry compare_zero)

def forLookupJump (v : BitVec 8) := !(v == 1#8)
def forLookupTarget (v : BitVec 8) : Site := if forLookupJump v then 53 else 40
def forLookupTrace (base : Address) : List Access := [mark base 38,mark base 39]

def forLookupFlags (v : BitVec 8) := (AddWithCarry32 (v.zeroExtend 32) (~~~1#32) true).2

private theorem forLookupTest : ∀ v : BitVec 8, (!(forLookupFlags v).z) = forLookupJump v := by
  decide +kernel

def forLookupState (base : Address) (v : BitVec 8) (s : State) :=
  (s.setPState (forLookupFlags v)).setPC (sitePC base (forLookupTarget v))

theorem forLookup_run {initial s : State} {v : BitVec 8} (entry : SaveEntry initial)
    (cur : Cursor initial 38 s) (arg : s.readReg64 (.gpr 9) = v.zeroExtend 64) :
    Replay initial.pc (continuation initial) s (forLookupTrace initial.pc) (forLookupState initial.pc v s) ∧
      Cursor initial (forLookupTarget v) (forLookupState initial.pc v s) := by
  let u := (s.setPState (forLookupFlags v)).setPC (sitePC initial.pc 39)
  have cmp : (program initial.pc).evalInst instructions[38]! s = u := by
    change (s.setPState (AddWithCarry32 ((((s.readReg64 (.gpr 9)).setWidth 32).setWidth 64).setWidth 32)
      (~~~1#32) true).2).setPC (s.pc + 4#64) = _
    rw [cur.pc,arg,site_edge _ 38 39 _ rfl]
    simp [u,forLookupFlags,BitVec.zeroExtend,BitVec.setWidth_setWidth]
  have first := retire_at entry 38 cur.image cur.live cur.pc cmp
  change Replay _ _ _ [⟨s.pc,none,none⟩] _ at first
  rw [cur.pc] at first
  have test : (!u.pstate.z) = forLookupJump v := forLookupTest v
  have jump : (program initial.pc).evalInst instructions[39]! u = forLookupState initial.pc v s := by
    change (if !u.pstate.z then u.setPC (sitePC initial.pc 39 + 56)
      else u.setPC (sitePC initial.pc 39 + 4#64)) = u.setPC (sitePC initial.pc (forLookupTarget v))
    rw [test,site_edge _ 39 53 _ rfl,site_edge _ 39 40 _ rfl,forLookupTarget]
    split <;> rfl
  have path := retire_at (current := u) entry 39 cur.image cur.live rfl jump
  exact ⟨first.append path,rfl,cur.live,cur.image⟩

def itemsNext (pos endAt : Address) : Site :=
  if decide (endAt.toNat ≤ pos.toNat) then 89 else 64

def itemsState (base pos endAt : Address) (s : State) :=
  (s.setPState (compareFlags pos endAt)).setPC (sitePC base (itemsNext pos endAt))

def itemsTrace (base : Address) := [mark base 62,mark base 63]

theorem items_run {initial s : State} {pos endAt : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 62 s) (count : s.readReg64 (.gpr 20) = pos)
    (bound : s.readReg64 (.gpr 21) = endAt) :
    Replay initial.pc (continuation initial) s (itemsTrace initial.pc) (itemsState initial.pc pos endAt s) ∧
      Cursor initial (itemsNext pos endAt) (itemsState initial.pc pos endAt s) := by
  let t := (s.setPState (compareFlags pos endAt)).setPC (sitePC initial.pc 63)
  have effect : (program initial.pc).evalInst instructions[62]! s = t := by
    change (s.setPState (compareFlags (s.readReg64 (.gpr 20)) (s.readReg64 (.gpr 21) <<< (0 : Nat)))).setPC (s.pc + 4#64) = _
    rw [count,bound,BitVec.shiftLeft_zero,cur.pc,site_edge _ 62 63 _ rfl]
  have cmp := retire_at (current := s) entry 62 cur.image cur.live cur.pc effect
  rw [show observe s instructions[(62 : Site).val]! = mark initial.pc 62 from
    congrArg (fun p => (⟨p,none,none⟩ : Access)) cur.pc] at cmp
  have jump : (program initial.pc).evalInst instructions[63]! t = itemsState initial.pc pos endAt s := by
    change (if (compareFlags pos endAt).c then t.setPC (sitePC initial.pc 63 + (104))
      else t.setPC (sitePC initial.pc 63 + 4#64)) = _
    rw [compare_carry,site_edge _ 63 89 _ rfl,site_edge _ 63 64 _ rfl]
    change (if decide (endAt.toNat ≤ pos.toNat) then t.setPC _ else t.setPC _) = _
    unfold itemsState itemsNext
    split <;> rfl
  have branch := retire_at (current := t) entry 63 cur.image cur.live rfl jump
  exact ⟨cmp.append branch,rfl,cur.live,cur.image⟩

end Discv5.OnNodes.ARM64
