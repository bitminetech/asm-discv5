import Proofs.Discv5WakeupRISCV64Memory
import Proofs.Discv5WakeupRISCV64Minimum

namespace Discv5.Wakeup.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement Access stack stackPointer patchWord word_regs)
open Discv5.Action.RISCV64 (region_span aligned_offset)

set_option maxRecDepth 14500
set_option maxHeartbeats 2600000

inductive Saved where | link | minimum | state | scratch
  deriving DecidableEq

def Saved.reg : Saved → Gpr
  | .link => .ra | .minimum => .s0 | .state => .s1 | .scratch => .s10

def Saved.offset : Saved → Nat
  | .link => 0 | .minimum => 8 | .state => 16 | .scratch => 88

def Saved.address (save : Saved) (s : Machine) : Address :=
  (stack s).base + BitVec.ofNat 64 save.offset

def Saved.spill : Saved → Index
  | .link => 1 | .minimum => 2 | .state => 3 | .scratch => 4
def Saved.spilled : Saved → Index
  | .link => 2 | .minimum => 3 | .state => 4 | .scratch => 5

def Saved.restore : Saved → Index
  | .link => 36 | .minimum => 37 | .state => 38 | .scratch => 39
def Saved.restored : Saved → Index
  | .link => 37 | .minimum => 38 | .state => 39 | .scratch => 40

theorem stack_nat {p : Placement} {s : Machine} {base : Address} (entry : FrameEntry p s base) :
    (stack s).base.toNat = (stackPointer s).toNat - 112 :=
  BitVec.toNat_sub_of_le entry.stackLower

theorem stack_valid {p : Placement} {s : Machine} {base : Address} (entry : FrameEntry p s base) :
    (stack s).Valid := by
  change (stack s).base.toNat + 112 ≤ 2^64
  rw [stack_nat entry]
  have bound := (stackPointer s).isLt
  omega

theorem saved_span {p : Placement} {s : Machine} {base : Address} (entry : FrameEntry p s base)
    (save : Saved) : Span (stack s) (save.address s) 8 ∧ (save.address s).toNat % 8 = 0 := by
  have fit : save.offset + 8 ≤ 112 := by cases save <;> decide
  have offset : save.offset % 8 = 0 := by cases save <;> decide
  have valid := stack_valid entry
  have lower := entry.stackLower
  have aligned := entry.stackAligned
  refine ⟨region_span valid fit, ?_⟩
  unfold Saved.address
  apply aligned_offset
  · change (stack s).base.toNat + 112 ≤ 2^64 at valid
    omega
  · rw [stack_nat entry]
    omega
  · exact offset

theorem Gpr.read_store (p : Placement) (base : Address) (i : Index) (s : Machine) (reg : Gpr)
    (addr value next : Address) : reg.read (storeAdvance p base i s addr value next) = reg.read s := by
  cases reg <;>
    simp (config := {decide := true}) only [Gpr.read, storeAdvance, prepared, read_put_other, word_regs]

theorem Saved.push {p : Placement} {initial s : Machine} {base : Address} (save : Saved)
    (entry : FrameEntry p initial base) (cursor : Cursor p initial base save.spill s)
    (sp : Gpr.read s .sp = some (stack initial).base) (value : Address)
    (ready : Gpr.read s save.reg = some value) :
    let t := storeAdvance p base save.spill s (save.address initial) value (sitePC base save.spilled)
    Replay base (Discv5.LogDistance.RISCV64.link initial) s [event base save.spill (save.address initial)] t ∧ Cursor p initial base save.spilled t := by
  have address : (stack initial).base + (BitVec.ofNat 12 save.offset).signExtend 64 = save.address initial := by
    cases save <;> rfl
  obtain ⟨span, aligned⟩ := saved_span entry save
  have span' : ∀ i < 8, CanWrite p initial ((stack initial).base +
      (BitVec.ofNat 12 save.offset).signExtend 64 + BitVec.ofNat 64 i) := by
    rw [address]
    exact fun i hi => .inl (span i hi)
  have run := cursor.storeAt (j:=save.spilled) entry save.reg .sp value (stack initial).base (BitVec.ofNat 12 save.offset)
    ((Gpr.read_prepared _ _ _ _).trans sp) ((Gpr.read_prepared _ _ _ _).trans ready)
    (by cases save <;> rfl) (by cases save <;> rfl) (by simp [datum, Gpr.number, Gpr.read] at sp ⊢; rw [sp]; rfl)
    span' (by rw [address]; exact aligned)
  dsimp only at run
  rw [address] at run
  exact run

structure SavedValues (s : Machine) where
  minimum : Address
  state : Address
  scratch : Address
  originalMinimum : Gpr.read s .s0 = some minimum
  originalState : Gpr.read s .s1 = some state
  originalScratch : Gpr.read s .s10 = some scratch

def Saved.value {s : Machine} (save : Saved) (values : SavedValues s) : Address :=
  match save with
  | .link => Discv5.LogDistance.RISCV64.link s
  | .minimum => values.minimum
  | .state => values.state
  | .scratch => values.scratch

theorem Saved.known {p : Placement} {s : Machine} {base : Address} (entry : FrameEntry p s base)
    (save : Saved) (values : SavedValues s) : Gpr.read s save.reg = some (save.value values) := by
  cases save
  · exact entry.linkReg
  · exact values.originalMinimum
  · exact values.originalState
  · exact values.originalScratch

def frameOpened (base : Address) (s : Machine) : Machine :=
  writeAdvance base 0 s .sp (stack s).base (sitePC base 1)

def pushed (p : Placement) (base : Address) (s : Machine) (save : Saved) (values : SavedValues s)
    (current : Machine) : Machine :=
  storeAdvance p base save.spill current (save.address s) (save.value values) (sitePC base save.spilled)

def prologueState (p : Placement) (base : Address) (s : Machine) (values : SavedValues s) : Machine :=
  pushed p base s .scratch values
    (pushed p base s .state values (pushed p base s .minimum values (pushed p base s .link values (frameOpened base s))))

def prologueTrace (base : Address) (s : Machine) : List Access :=
  [event base 0, event base 1 (Saved.link.address s), event base 2 (Saved.minimum.address s),
    event base 3 (Saved.state.address s), event base 4 (Saved.scratch.address s)]

theorem pushed_reads {p : Placement} {base : Address} {s : Machine} (save : Saved) (values : SavedValues s)
    (current : Machine) (reg : Gpr) : reg.read (pushed p base s save values current) = reg.read current :=
  Gpr.read_store _ _ _ _ _ _ _ _

theorem prologue_read_other {p : Placement} {base : Address} {s : Machine} (values : SavedValues s)
    (reg : Gpr) (different : reg ≠ .sp) : reg.read (prologueState p base s values) = reg.read s := by
  simp only [prologueState, pushed_reads, frameOpened]
  exact Gpr.read_other _ _ _ _ _ _ _ different

theorem prologue_sp {p : Placement} {base : Address} {s : Machine} (values : SavedValues s) :
    Gpr.read (prologueState p base s values) .sp = some (stack s).base := by
  simp only [prologueState, pushed_reads, frameOpened]
  exact Gpr.read_result _ _ _ _ _ _ (by decide)

set_option maxHeartbeats 10000000 in
theorem prologue {p : Placement} {s : Machine} {base : Address}
    (entry : FrameEntry p s base) (values : SavedValues s) :
    Replay base (link s) s (prologueTrace base s) (prologueState p base s values) ∧
      Cursor p s base 5 (prologueState p base s values) := by
  have zero : sitePC base 0 = base := BitVec.add_zero base
  have cursor : Cursor p s base 0 s := ⟨Frame.refl p s, zero.symm ▸ entry.pc⟩
  have ready := cursor.addAt (j:=1) entry .sp .sp (stackPointer s) (-112)
    ((Gpr.read_prepared _ _ _ _).trans entry.stackReg) rfl rfl
  have spValue : stackPointer s + (-112 : BitVec 12).signExtend 64 = (stack s).base := by
    change stackPointer s + (-112#64) = stackPointer s - 112#64
    exact (BitVec.sub_eq_add_neg _ _).symm
  dsimp only at ready
  rw [spValue] at ready
  let opened := frameOpened base s
  have first : Replay base (link s) s [event base 0] opened := ready.1
  have at1 : Cursor p s base 1 opened := ready.2
  have getSP : Gpr.read opened .sp = some (stack s).base := Gpr.read_result _ _ _ _ _ _ (by decide)
  have regOther (reg : Gpr) (different : reg ≠ .sp) : reg.read opened = reg.read s :=
    Gpr.read_other _ _ _ _ _ _ _ different
  obtain ⟨second, at2⟩ := Saved.link.push entry at1 getSP (link s)
    ((regOther .ra (by decide)).trans entry.linkReg)
  let a := pushed p base s .link values opened
  obtain ⟨third, at3⟩ := Saved.minimum.push entry at2
    ((pushed_reads .link values opened .sp).trans getSP) values.minimum
    ((pushed_reads .link values opened .s0).trans ((regOther .s0 (by decide)).trans values.originalMinimum))
  let b := pushed p base s .minimum values a
  obtain ⟨fourth, at4⟩ := Saved.state.push entry at3
    (by change Gpr.read b .sp = _; simp only [b, a, pushed_reads]; exact getSP) values.state
    (by change Gpr.read b .s1 = _; simp only [b, a, pushed_reads]; exact (regOther .s1 (by decide)).trans values.originalState)
  let c := pushed p base s .state values b
  obtain ⟨fifth, at5⟩ := Saved.scratch.push entry at4
    (by change Gpr.read c .sp = _; simp only [c, b, a, pushed_reads]; exact getSP) values.scratch
    (by change Gpr.read c .s10 = _; simp only [c, b, a, pushed_reads]; exact (regOther .s10 (by decide)).trans values.originalScratch)
  exact ⟨first.append (second.append (third.append (fourth.append fifth))), at5⟩

end Discv5.Wakeup.RISCV64
