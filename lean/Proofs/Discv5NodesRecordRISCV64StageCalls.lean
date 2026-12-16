import Proofs.Discv5NodesRecordRISCV64SelfLoan

namespace Discv5.NodesRecord.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000


def identifierTrace (base : Address) :=
  [mark base 96,
   mark base 97,
   mark base 98,
   mark base 99,
   mark base 100,
   mark base 101,
   mark base 102,
   mark base 103,mark base 104]

def sendIdentifier (l : Layout) (base : Address) (s : Machine) :=
  let t97 := advanceData s (sitePC base 97) .x17 12288#64
  let t98 := advanceData t97 (sitePC base 98) .x17 13168#64
  let t99 := advanceData t98 (sitePC base 99) .x20 l.view.base
  let t100 := advanceData t99 (sitePC base 100) .x10 l.view.base
  let t101 := advanceData t100 (sitePC base 101) .x17 4096#64
  let t102 := advanceData t101 (sitePC base 102) .x17 2264#64
  let t103 := advanceData t102 (sitePC base 103) .x11 l.output.base
  let t104 := advanceData t103 (sitePC base 104) .x12 32#64
  called t104 (childPC base .copy) (sitePC base 105)

theorem send_identifier {l : Layout} {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 96))
    (work : s.regs.get? .x26 = some l.workspace.base)
    (aligned : Sail.BitVec.access (childPC base .copy) 0 = 0#1) :
    BodyReplay base stop s (identifierTrace base) (sendIdentifier l base s) ∧
    Kept s (sendIdentifier l base s) := by
  let t97 := advanceData s (sitePC base 97) .x17 12288#64
  let t98 := advanceData t97 (sitePC base 98) .x17 13168#64
  let t99 := advanceData t98 (sitePC base 99) .x20 l.view.base
  let t100 := advanceData t99 (sitePC base 100) .x10 l.view.base
  let t101 := advanceData t100 (sitePC base 101) .x17 4096#64
  let t102 := advanceData t101 (sitePC base 102) .x17 2264#64
  let t103 := advanceData t102 (sitePC base 103) .x11 l.output.base
  let t104 := advanceData t103 (sitePC base 104) .x12 32#64
  have k97 : Kept s t97 := advance_kept (.refl s) _ _ _ rfl
  have k98 : Kept s t98 := advance_kept k97 _ _ _ rfl
  have k99 : Kept s t99 := advance_kept k98 _ _ _ rfl
  have k100 : Kept s t100 := advance_kept k99 _ _ _ rfl
  have k101 : Kept s t101 := advance_kept k100 _ _ _ rfl
  have k102 : Kept s t102 := advance_kept k101 _ _ _ rfl
  have k103 : Kept s t103 := advance_kept k102 _ _ _ rfl
  have k104 : Kept s t104 := advance_kept k103 _ _ _ rfl
  have r96 : BodyReplay base stop s [mark base 96] t97 := by
    let z := put (put s .nextPC (fallPC base 96)) .x17 12288#64
    have eff : (Discv5.NodeFind.RISCV64.executeScalar (siteAt 96).scalar).run
        (put s .nextPC (fallPC base 96)) = .ok (.Retire_Success ()) z := rfl
    have next : z.regs.get? .nextPC = some (fallPC base 96) :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    have run := retire_at (region _ (.refl s) rfl) 96 pc eff next
    unfold z at run
    rw [fallPC,pc_add _ 96 97 _ rfl] at run
    exact run
  have r97 : BodyReplay base stop t97 [mark base 97] t98 := by
    have reg97_17 : t97.regs.get? .x17 = some 12288#64 := by
      exact advance_value _ _ _ _ (by decide)
    have run := add_register_immediate (region _ k97 rfl) 97 (read_put _ _ _)
      (.Regidx 17) (.Regidx 17) 880 12288#64 rfl reg97_17
    rw [registerStep,fallPC,pc_add _ 97 98 _ rfl] at run
    exact run
  have r98 : BodyReplay base stop t98 [mark base 98] t99 := by
    have reg98_26 : t98.regs.get? .x26 = some l.workspace.base := by
      unfold t98 t97
      repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      exact work
    have reg98_17 : t98.regs.get? .x17 = some 13168#64 := by
      exact advance_value _ _ _ _ (by decide)
    have run := add_registers (region _ k98 rfl) 98 (read_put _ _ _)
      (.Regidx 17) (.Regidx 26) (.Regidx 20) l.workspace.base 13168#64 rfl reg98_26 reg98_17
    rw [registerStep,fallPC,pc_add _ 98 99 _ rfl] at run
    exact run
  have r99 : BodyReplay base stop t99 [mark base 99] t100 := by
    have reg99_20 : t99.regs.get? .x20 = some l.view.base := by
      exact advance_value _ _ _ _ (by decide)
    have run := move_register (region _ k99 rfl) 99 (read_put _ _ _)
      (.Regidx 20) (.Regidx 10) l.view.base rfl reg99_20
    rw [registerStep,fallPC,pc_add _ 99 100 _ rfl] at run
    exact run
  have r100 : BodyReplay base stop t100 [mark base 100] t101 := by
    let z := put (put t100 .nextPC (fallPC base 100)) .x17 4096#64
    have eff : (Discv5.NodeFind.RISCV64.executeScalar (siteAt 100).scalar).run
        (put t100 .nextPC (fallPC base 100)) = .ok (.Retire_Success ()) z := rfl
    have next : z.regs.get? .nextPC = some (fallPC base 100) :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    have run := retire_at (region _ k100 rfl) 100 (read_put _ _ _) eff next
    unfold z at run
    rw [fallPC,pc_add _ 100 101 _ rfl] at run
    exact run
  have r101 : BodyReplay base stop t101 [mark base 101] t102 := by
    have reg101_17 : t101.regs.get? .x17 = some 4096#64 := by
      exact advance_value _ _ _ _ (by decide)
    have run := add_register_immediate (region _ k101 rfl) 101 (read_put _ _ _)
      (.Regidx 17) (.Regidx 17) (-1832) 4096#64 rfl reg101_17
    rw [registerStep,fallPC,pc_add _ 101 102 _ rfl] at run
    exact run
  have r102 : BodyReplay base stop t102 [mark base 102] t103 := by
    have reg102_26 : t102.regs.get? .x26 = some l.workspace.base := by
      unfold t102 t101 t100 t99 t98 t97
      repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      exact work
    have reg102_17 : t102.regs.get? .x17 = some 2264#64 := by
      exact advance_value _ _ _ _ (by decide)
    have run := add_registers (region _ k102 rfl) 102 (read_put _ _ _)
      (.Regidx 17) (.Regidx 26) (.Regidx 11) l.workspace.base 2264#64 rfl reg102_26 reg102_17
    rw [registerStep,fallPC,pc_add _ 102 103 _ rfl] at run
    exact run
  have r103 : BodyReplay base stop t103 [mark base 103] t104 := by
    have run := add_register_immediate (region _ k103 rfl) 103 (read_put _ _ _)
      (.Regidx 0) (.Regidx 12) 32 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 103 104 _ rfl] at run
    exact run
  have r104 : BodyReplay base stop t104 [mark base 104] (sendIdentifier l base s) :=
    call (region _ k104 rfl) 104 105 (read_put _ _ _) .copy (-13360) rfl rfl rfl aligned
      (region _ (kept_put k104 .nextPC _ rfl) rfl).compressed
  exact ⟨r96.append (r97.append (r98.append (r99.append (r100.append (r101.append (r102.append ((r103.append r104)))))))),
    kept_put (kept_put (kept_put k104 .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

def keyTrace (base : Address) :=
  [mark base 105,
   mark base 106,
   mark base 107,
   mark base 108,
   mark base 109,mark base 110]

def sendKey (l : Layout) (base : Address) (s : Machine) :=
  let t106 := advanceData s (sitePC base 106) .x10 (l.view.base+32#64)
  let t107 := advanceData t106 (sitePC base 107) .x17 4096#64
  let t108 := advanceData t107 (sitePC base 108) .x17 2296#64
  let t109 := advanceData t108 (sitePC base 109) .x11 (l.workspace.base+2296#64)
  let t110 := advanceData t109 (sitePC base 110) .x12 33#64
  called t110 (childPC base .copy) (sitePC base 111)

theorem send_key {l : Layout} {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 105))
    (work : s.regs.get? .x26 = some l.workspace.base)
    (buffer : s.regs.get? .x20 = some l.view.base)
    (aligned : Sail.BitVec.access (childPC base .copy) 0 = 0#1) :
    BodyReplay base stop s (keyTrace base) (sendKey l base s) ∧
    Kept s (sendKey l base s) := by
  let t106 := advanceData s (sitePC base 106) .x10 (l.view.base+32#64)
  let t107 := advanceData t106 (sitePC base 107) .x17 4096#64
  let t108 := advanceData t107 (sitePC base 108) .x17 2296#64
  let t109 := advanceData t108 (sitePC base 109) .x11 (l.workspace.base+2296#64)
  let t110 := advanceData t109 (sitePC base 110) .x12 33#64
  have k106 : Kept s t106 := advance_kept (.refl s) _ _ _ rfl
  have k107 : Kept s t107 := advance_kept k106 _ _ _ rfl
  have k108 : Kept s t108 := advance_kept k107 _ _ _ rfl
  have k109 : Kept s t109 := advance_kept k108 _ _ _ rfl
  have k110 : Kept s t110 := advance_kept k109 _ _ _ rfl
  have r105 : BodyReplay base stop s [mark base 105] t106 := by
    have reg105_20 : s.regs.get? .x20 = some l.view.base := by
      exact buffer
    have run := add_register_immediate (region _ (.refl s) rfl) 105 pc
      (.Regidx 20) (.Regidx 10) 32 l.view.base rfl reg105_20
    rw [registerStep,fallPC,pc_add _ 105 106 _ rfl] at run
    exact run
  have r106 : BodyReplay base stop t106 [mark base 106] t107 := by
    let z := put (put t106 .nextPC (fallPC base 106)) .x17 4096#64
    have eff : (Discv5.NodeFind.RISCV64.executeScalar (siteAt 106).scalar).run
        (put t106 .nextPC (fallPC base 106)) = .ok (.Retire_Success ()) z := rfl
    have next : z.regs.get? .nextPC = some (fallPC base 106) :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    have run := retire_at (region _ k106 rfl) 106 (read_put _ _ _) eff next
    unfold z at run
    rw [fallPC,pc_add _ 106 107 _ rfl] at run
    exact run
  have r107 : BodyReplay base stop t107 [mark base 107] t108 := by
    have reg107_17 : t107.regs.get? .x17 = some 4096#64 := by
      exact advance_value _ _ _ _ (by decide)
    have run := add_register_immediate (region _ k107 rfl) 107 (read_put _ _ _)
      (.Regidx 17) (.Regidx 17) (-1800) 4096#64 rfl reg107_17
    rw [registerStep,fallPC,pc_add _ 107 108 _ rfl] at run
    exact run
  have r108 : BodyReplay base stop t108 [mark base 108] t109 := by
    have reg108_26 : t108.regs.get? .x26 = some l.workspace.base := by
      unfold t108 t107 t106
      repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      exact work
    have reg108_17 : t108.regs.get? .x17 = some 2296#64 := by
      exact advance_value _ _ _ _ (by decide)
    have run := add_registers (region _ k108 rfl) 108 (read_put _ _ _)
      (.Regidx 17) (.Regidx 26) (.Regidx 11) l.workspace.base 2296#64 rfl reg108_26 reg108_17
    rw [registerStep,fallPC,pc_add _ 108 109 _ rfl] at run
    exact run
  have r109 : BodyReplay base stop t109 [mark base 109] t110 := by
    have run := add_register_immediate (region _ k109 rfl) 109 (read_put _ _ _)
      (.Regidx 0) (.Regidx 12) 33 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 109 110 _ rfl] at run
    exact run
  have r110 : BodyReplay base stop t110 [mark base 110] (sendKey l base s) :=
    call (region _ k110 rfl) 110 111 (read_put _ _ _) .copy (-13382) rfl rfl rfl aligned
      (region _ (kept_put k110 .nextPC _ rfl) rfl).compressed
  exact ⟨r105.append (r106.append (r107.append (r108.append ((r109.append r110))))),
    kept_put (kept_put (kept_put k110 .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

end Discv5.NodesRecord.RISCV64
