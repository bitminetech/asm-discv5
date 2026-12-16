import ImportedProofs.Discv5SendMessage.RISCV64Open

namespace Discv5.SendMessage.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {p : Placement} {s : Machine} {j : Nat} {code : Address → Prop}

open Discv5.Bucket.RISCV64 (stack pushState OrdinaryWordWrite)

def firstTrace (base : Address) (s : Machine) (work : Address) :=
  (observed s base (siteAt 0) :: spillTrace s base 13) ++ (contextTrace base work ++ flagTrace base work)

def firstState (p : Placement) (base : Address) (s : Machine) (l : Layout) :=
  flagged p (contextState (pushState p s base 13) base l.scratch.base l.target.base l.endpoint.base l.state) base l.scratch.base

private theorem first_live (l : Layout) (p : Placement) (base : Address) (s : Machine)
    (sp : (stack s).base = l.childSP) : Live (firstState p base s l) l := by
  unfold firstState flagged contextState
  have top := (setup_cursor p s base).2.1.trans (congrArg some sp)
  constructor
  all_goals
    rw [store_other _ _ _ _ _ _ _ (by decide) (by decide)]
    repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  all_goals first | exact top | exact advance_value _ _ _ _ (by decide)

theorem opening {base : Address} (entry : SaveEntry p s base)
    (v : l.Valid i) (a : l.isa = .riscv64) (sp : l.sp = stackPointer s)
    (sep : CodeSeparate l code) (input : Inputs (ramView p s) l i)
    (work : s.regs.get? .x10 = some l.scratch.base) (peer : s.regs.get? .x11 = some l.target.base)
    (ep : s.regs.get? .x12 = some l.endpoint.base)
    (distinct : ∀ u b, (scope l code).protected u → (stack s).Contains b →
      p.physical u = p.physical b → u = b)
    (map : Mapping p (scope l code).protected (l.header.base+32))
    (access : let u := pushState p s base 13
      ∀ t, Kept u t → t.mem = u.mem → Ready p t base (link s) ∧ WordRead p t (l.scratch.base+8))
    (store : let u := contextState (pushState p s base 13) base l.scratch.base l.target.base l.endpoint.base l.state
      ∀ t, Kept u t → t.mem = u.mem → Ready p t base (link s) ∧
        OrdinaryWordWrite t (l.header.base+32) (p.physical (l.header.base+32))) :
    let t := firstState p base s l
    BodyReplay base (link s) s (firstTrace base s l.scratch.base) t ∧
      t.regs.get? .PC = some (sitePC base 20) ∧ Live t l ∧
      Opening l i code (ramView p s) (ramView p (pushState p s base 13)) (ramView p t) := by
  obtain ⟨same,ptr⟩ := save_data entry v a sp code distinct input
  let c := contextState (pushState p s base 13) base l.scratch.base l.target.base l.endpoint.base l.state
  have effect := flag_effect (s := c) (held := (scope l code).protected) base l.scratch.base map
  have top : (stack s).base = l.childSP := by
    unfold Layout.childSP Layout.own Layout.linkBytes
    rw [a,sp]
    rfl
  have aligned : (l.scratch.base+1200+32).toNat % 8 = 0 := by
    have room := v.room
    have ok := offset_aligned (off := 1232) (n := 8) v.scratch (by omega) (by decide) (by decide)
    change (l.header.base+32).toNat % 8 = 0
    rw [flag_addr]
    exact ok.2
  have save := setup_cursor p s base
  obtain ⟨run,_,pc⟩ := context_run (s := pushState p s base 13)
    (fun t h eq => (access t h eq).1) (fun t h eq => (access t h eq).2) save.1
    (save.2.2.2.1.trans work) (save.2.2.2.2.trans peer)
    ((push_preserves p s base .x12 (by decide) (by decide) (by decide) 13).trans ep) ptr
  have loaded : c.regs.get? .x26 = some l.scratch.base := by
    unfold c contextState
    repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact advance_value _ _ _ _ (by decide)
  obtain ⟨endRun,_,next⟩ := flag_run (s := c) (fun t h eq => (store t h eq).1)
    (fun t h eq => (store t h eq).2) aligned pc loaded
  exact ⟨(setup entry).1.append (run.append endRun),next,first_live l p base s top,
    open_flag v sep input same effect⟩

end Discv5.SendMessage.RISCV64
