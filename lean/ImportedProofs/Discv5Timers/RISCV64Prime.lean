import Proofs.Discv5TimersRISCV64Init
import ImportedProofs.Discv5Timers.RISCV64Mark

namespace Discv5.Timers.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view Access advanceData)
open Discv5.NodeAdd.RISCV64 (Kept branchState)

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

theorem advance_read (s : Machine) (pc : Word) (r : Register) (v : RegisterType r) (h : r ≠ .PC) :
    (advanceData s pc r v).regs.get? r = some v := by
  unfold advanceData
  rw [read_put_other _ _ _ _ h,read_put]

def beginTrace (base work : Word) : List Access :=
  setupEvents base ++ readStateTrace base work ++
    readClockTrace base work ++ requestsTrace base

def beginState (base work state now : Word) (s : Machine) :=
  requestsState base state (readClockState base now
    (readStateState base state (setupCall s base work)))

theorem begin_run {p : Placement} {base stop : Word} {s : Machine} {work state now : Word}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 14))
    (arg : s.regs.get? .x10 = some work)
    (read8 : mappedBytes (view p s) (work+8) 8 = state)
    (g8 : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (work+8))
    (read24 : mappedBytes (view p s) (work+24) 8 = now)
    (g24 : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (work+24)) :
    let t := beginState base work state now s
    BodyReplay base stop s (beginTrace base work) t ∧
    Kept s t ∧ t.regs.get? .PC = some (sitePC base 21) ∧
    t.mem = s.mem ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧
    t.regs.get? .x18 = some (state + 233136) ∧ t.regs.get? .x19 = some (32) ∧
    t.regs.get? .x9 = some (state) ∧ t.regs.get? .x20 = some (now) ∧ t.regs.get? .x26 = some (work) := by
  obtain ⟨r0,k0⟩ := setup_call region pc arg
  have ptr : (setupCall s base work).regs.get? .x26 = some work := advance_read _ _ _ _ (by decide)
  obtain ⟨r1,k1⟩ := readState_run (word := state) (fun t h e => region t (k0.trans h) e)
    (read_put _ _ _) ptr (fun t h e => g8 t (k0.trans h) e) read8
  have ku := k0.trans k1
  let u := readStateState base state (setupCall s base work)
  have src : u.regs.get? .x26 = some work :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ptr
  obtain ⟨r2,k2⟩ := readClock_run (word := now) (fun t h e => region t (ku.trans h) e)
    (read_put _ _ _) src (fun t h e => g24 t (ku.trans h) e) read24
  have kv := ku.trans k2
  have loc : (readClockState base now u).regs.get? .x9 = some state :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans (advance_read _ _ _ _ (by decide))
  obtain ⟨r3,k3⟩ := requests_run (fun t h e => region t (kv.trans h) e) (read_put _ _ _) loc
  refine ⟨((r0.append r1).append r2).append r3,kv.trans k3,read_put _ _ _,rfl,?_,?_,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [beginState,requestsState,readClockState,readStateState,setupCall,
    advance_other,advance_read]

theorem seed_run {p : Placement} {base stop : Word} {s : Machine} {state : Word} {i : Input}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 37))
    (ptr : s.regs.get? .x9 = some (state)) (clock : s.regs.get? .x20 = some (i.now)) :
    let t := candidatesState base state s
    BodyReplay base stop s (candidatesTrace base) t ∧
    Kept s t ∧ Track base t t (state+2096) i 0 ∧
    t.mem = s.mem ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧
    t.regs.get? .x9 = s.regs.get? .x9 ∧
    t.regs.get? .x20 = s.regs.get? .x20 ∧
    t.regs.get? .x26 = s.regs.get? .x26 := by
  obtain ⟨run,h⟩ := candidates_run region pc ptr
  refine ⟨run,h,⟨.refl _,read_put _ _ _,rfl,rfl,rfl,rfl,?_,?_,?_,?_⟩,rfl,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [candidatesState,advance_read,advance_other,entryAt,
    remaining,bestBefore,oldest,bestAddress,Nat.mul_zero,Nat.sub_zero,BitVec.add_zero,clock]
  all_goals rfl

theorem lookup_seed_run {p : Placement} {base stop : Word} {s : Machine} {state : Word}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 80))
    (ptr : s.regs.get? .x9 = some (state)) :
    let t := lookupsState base state s
    BodyReplay base stop s (lookupsTrace base) t ∧
    Kept s t ∧ t.regs.get? .PC = some (sitePC base 84) ∧
    t.regs.get? .x18 = some (state + 238000) ∧ t.regs.get? .x19 = some (4) ∧
    t.mem = s.mem ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧
    t.regs.get? .x9 = s.regs.get? .x9 ∧
    t.regs.get? .x20 = s.regs.get? .x20 ∧
    t.regs.get? .x26 = s.regs.get? .x26 := by
  obtain ⟨run,h⟩ := lookups_run region pc ptr
  refine ⟨run,h,read_put _ _ _,?_,?_,rfl,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [lookupsState,advance_read,advance_other]

end Discv5.Timers.RISCV64
