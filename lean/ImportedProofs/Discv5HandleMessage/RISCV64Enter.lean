import ImportedProofs.Discv5HandleMessage.RISCV64Fill

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 6000000

open SendMessage (Layout Word)
open PacketEncode.RISCV64 (ramView view_word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {p : Placement} {base stop : Address} {s : Machine}

def enterTrace (base : Address) (l : Layout) :=
  itemsTrace base ++ itemsCapacityTrace base (OnPong.itemsArea l).base ++ decodeArgsTrace base

def enterState (p : Placement) (base : Address) (l : Layout) (s : Machine) :=
  let t := itemsState base l.scratch.base s
  let u := itemsCapacityState p base (OnPong.itemsArea l).base 40984 t
  decodeArgsState base (encodedArea l).base u

theorem enter_run (region : RegionReady p s base stop)
    (pc : s.regs.get? .PC = some (sitePC base 37))
    (work : s.regs.get? .x26 = some l.scratch.base)
    (ptr : s.regs.get? .x19 = some (encodedArea l).base)
    (grant : CanStore p (itemsState base l.scratch.base s) base 42 ((OnPong.itemsArea l).base + 0#64))
    (after : RegionReady p (itemsCapacityState p base (OnPong.itemsArea l).base 40984
      (itemsState base l.scratch.base s)) base stop) :
    BodyReplay base stop s (enterTrace base l) (enterState p base l s) ∧ Kept s (enterState p base l s) ∧
      (enterState p base l s).regs.get? .PC = some (sitePC base 44) := by
  obtain ⟨a,k⟩ := items_run region pc work
  let t := itemsState base l.scratch.base s
  have addr : t.regs.get? .x11 = some (OnPong.itemsArea l).base := by
    unfold t itemsState
    dsimp only
    repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact advance_here _ _ _ _ (by decide)
  have cap : t.regs.get? .x5 = some 40984 := advance_here _ _ _ _ (by decide)
  have b := itemsCapacity_run (s := t) (p := p) (base := base) (stop := stop)
    (fun w kw e => region w (k.trans kw) e) (read_put _ _ _) addr cap grant.1 grant.2
  let u := itemsCapacityState p base (OnPong.itemsArea l).base 40984 t
  have next : u.regs.get? .PC = some (sitePC base 43) := by
    rw [← show fallPC base 42 = sitePC base 43 from pc_add _ _ _ _ rfl]
    exact read_put _ _ _
  have src : u.regs.get? .x19 = some (encodedArea l).base := by
    simp (disch := decide) only [u,itemsCapacityState,stored_reg,t,itemsState,advance_other,ptr]
  obtain ⟨c,kc⟩ := decodeArgs_run after next src
  have ku : Kept t u := stored_kept _ _ _ _ _ _
  exact ⟨(a.append b).append c,k.trans (ku.trans kc),read_put _ _ _⟩

theorem enter_args (p : Placement) (base : Address) (l : Layout) (s : Machine) :
    let t := enterState p base l s
    t.regs.get? .x10 = some (encodedArea l).base ∧
      t.regs.get? .x11 = some (OnPong.itemsArea l).base := by
  dsimp only [enterState,decodeArgsState,itemsCapacityState,itemsState]
  refine ⟨advance_here _ _ _ _ (by decide),?_⟩
  rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide),
    stored_reg _ _ _ _ _ _ _ (by decide) (by decide)]
  repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  exact advance_here _ _ _ _ (by decide)

end Discv5.HandleMessage.RISCV64
