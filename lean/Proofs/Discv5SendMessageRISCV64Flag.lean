import Proofs.Discv5SendMessageRISCV64Prepare

namespace Discv5.SendMessage.RISCV64
open Discv5.SetEndpoint.RISCV64 (decodeGPR)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.Bucket.RISCV64 (advanceData OrdinaryWordWrite patchWord patch_word_frame word_regs)
open Discv5.NodeAdd.RISCV64 (Kept volatile)


set_option maxRecDepth 32000
set_option maxHeartbeats 2400000

theorem advance_other (s : Machine) (pc : Address) (r : Register) (v : RegisterType r)
    (q : Register) (a : q ≠ .PC) (b : q ≠ r) (c : q ≠ .nextPC) :
    (advanceData s pc r v).regs.get? q = s.regs.get? q := by
  unfold advanceData
  rw [read_put_other _ _ _ _ a,read_put_other _ _ _ _ b,read_put_other _ _ _ _ c]

theorem advance_value (s : Machine) (pc : Address) (r : Register) (v : RegisterType r)
    (a : r ≠ .PC) : (advanceData s pc r v).regs.get? r = some v := by
  unfold advanceData
  rw [read_put_other _ _ _ _ a,read_put]

theorem store_other (p : Placement) (base : Address) (i : SiteIndex) (s : Machine)
    (addr x : Address) (q : Register) (a : q ≠ .PC) (b : q ≠ .nextPC) :
    (storedWord p base i s addr x).regs.get? q = s.regs.get? q := by
  unfold storedWord
  rw [read_put_other _ _ _ _ a,word_regs,read_put_other _ _ _ _ b]

theorem store_pc (p : Placement) (base : Address) (i j : SiteIndex) (s : Machine)
    (addr x : Address) (edge : BitVec.ofNat 64 (siteAt i).offset + BitVec.ofNat 64 (siteAt i).encoding.width =
      BitVec.ofNat 64 (siteAt j).offset) :
    (storedWord p base i s addr x).regs.get? .PC = some (sitePC base j) :=
  (read_put _ _ _).trans (congrArg some (pc_add _ i j _ edge))

def flagTrace (base work : Address) : List Access :=
  [mark base 18,observe (sitePC base 19) (siteAt 19) (work+1200+32)]

def flagged (p : Placement) (s : Machine) (base work : Address) :=
  let a := advanceData s (sitePC base 19) .x20 (work+1200)
  storedWord p base 19 a (work+1200+32) 0

theorem flag_run {p : Placement} {s : Machine} {base stop work : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (write : ∀ t, Kept s t → t.mem = s.mem →
      OrdinaryWordWrite t (work+1200+32) (p.physical (work+1200+32)))
    (aligned : (work+1200+32).toNat % 8 = 0)
    (pc : s.regs.get? .PC = some (sitePC base 18)) (arg : s.regs.get? .x26 = some work) :
    let t := flagged p s base work
    BodyReplay base stop s (flagTrace base work) t ∧ Kept s t ∧
      t.regs.get? .PC = some (sitePC base 20) := by
  let a := advanceData s (sitePC base 19) .x20 (work+1200)
  have ka : Kept s a := advance_kept (.refl s) _ _ _ rfl
  have r18 : BodyReplay base stop s [mark base 18] a := by
    have run := add_register_immediate (region s (.refl s) rfl) 18 pc
      (.Regidx 26) (.Regidx 20) 1200 work rfl arg
    rw [registerStep,fallPC,pc_add _ 18 19 _ rfl] at run
    exact run
  have dst : a.regs.get? .x20 = some (work+1200) := advance_value _ _ _ _ (by decide)
  have grant := write _ (kept_put ka .nextPC (fallPC base 19) rfl) rfl
  have r19 := store_dword (region a ka rfl) 19 (read_put _ _ _) (.Regidx 0) (.Regidx 20) 32
    (work+1200) 0 rfl dst rfl grant aligned
  have addr : effectiveAddress a (siteAt 19) = work+1200+32 := by
    change (a.regs.get? .x20).getD 0 + (32 : BitVec 12).signExtend 64 = _
    rw [dst]
    rfl
  dsimp only at r19
  rw [observed,addr] at r19
  let b := put a .nextPC (fallPC base 19)
  have kb := kept_put ka .nextPC (fallPC base 19) rfl
  let t := patchWord b (p.physical (work+1200+32)) 0
  have kt : Kept b t := ⟨fun _ _ => by unfold t; rw [word_regs],rfl,rfl,rfl,rfl⟩
  exact ⟨r18.append r19,kept_put (kb.trans kt) .PC _ rfl,store_pc p base 19 20 a _ _ rfl⟩

end Discv5.SendMessage.RISCV64
