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


def findTrace (base : Address) :=
  [mark base 112,
   mark base 113,mark base 114]

def sendFind (l : Layout) (base : Address) (s : Machine) :=
  let t113 := advanceData s (sitePC base 113) .x10 l.lookup
  let t114 := advanceData t113 (sitePC base 114) .x11 l.view.base
  called t114 (childPC base .find) (sitePC base 115)

theorem send_find {l : Layout} {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 112))
    (row : s.regs.get? .x19 = some l.lookup)
    (buffer : s.regs.get? .x20 = some l.view.base)
    (aligned : Sail.BitVec.access (childPC base .find) 0 = 0#1) :
    BodyReplay base stop s (findTrace base) (sendFind l base s) ∧
    Kept s (sendFind l base s) := by
  let t113 := advanceData s (sitePC base 113) .x10 l.lookup
  let t114 := advanceData t113 (sitePC base 114) .x11 l.view.base
  have k113 : Kept s t113 := advance_kept (.refl s) _ _ _ rfl
  have k114 : Kept s t114 := advance_kept k113 _ _ _ rfl
  have r112 : BodyReplay base stop s [mark base 112] t113 := by
    have reg112_19 : s.regs.get? .x19 = some l.lookup := by
      exact row
    have run := move_register (region _ (.refl s) rfl) 112 pc
      (.Regidx 19) (.Regidx 10) l.lookup rfl reg112_19
    rw [registerStep,fallPC,pc_add _ 112 113 _ rfl] at run
    exact run
  have r113 : BodyReplay base stop t113 [mark base 113] t114 := by
    have reg113_20 : t113.regs.get? .x20 = some l.view.base := by
      unfold t113
      repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      exact buffer
    have run := move_register (region _ k113 rfl) 113 (read_put _ _ _)
      (.Regidx 20) (.Regidx 11) l.view.base rfl reg113_20
    rw [registerStep,fallPC,pc_add _ 113 114 _ rfl] at run
    exact run
  have r114 : BodyReplay base stop t114 [mark base 114] (sendFind l base s) :=
    call (region _ k114 rfl) 114 115 (read_put _ _ _) .find (-3298) rfl rfl rfl aligned
      (region _ (kept_put k114 .nextPC _ rfl) rfl).compressed
  exact ⟨r112.append ((r113.append r114)),
    kept_put (kept_put (kept_put k114 .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

def emitTrace (base : Address) :=
  [mark base 116,mark base 117]

def sendEmit (l : Layout) (base : Address) (s : Machine) :=
  let t117 := advanceData s (sitePC base 117) .x10 l.workspace.base
  called t117 (childPC base .emit) (sitePC base 118)

theorem send_emit {l : Layout} {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 116))
    (work : s.regs.get? .x26 = some l.workspace.base)
    (aligned : Sail.BitVec.access (childPC base .emit) 0 = 0#1) :
    BodyReplay base stop s (emitTrace base) (sendEmit l base s) ∧
    Kept s (sendEmit l base s) := by
  let t117 := advanceData s (sitePC base 117) .x10 l.workspace.base
  have k117 : Kept s t117 := advance_kept (.refl s) _ _ _ rfl
  have r116 : BodyReplay base stop s [mark base 116] t117 := by
    have reg116_26 : s.regs.get? .x26 = some l.workspace.base := by
      exact work
    have run := move_register (region _ (.refl s) rfl) 116 pc
      (.Regidx 26) (.Regidx 10) l.workspace.base rfl reg116_26
    rw [registerStep,fallPC,pc_add _ 116 117 _ rfl] at run
    exact run
  have r117 : BodyReplay base stop t117 [mark base 117] (sendEmit l base s) :=
    call (region _ k117 rfl) 117 118 (read_put _ _ _) .emit (-4218) rfl rfl rfl aligned
      (region _ (kept_put k117 .nextPC _ rfl) rfl).compressed
  exact ⟨(r116.append r117),
    kept_put (kept_put (kept_put k117 .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

def insertTrace (base : Address) :=
  [mark base 121,
   mark base 122,
   mark base 123,mark base 124]

def sendInsert (l : Layout) (base : Address) (s : Machine) :=
  let t122 := advanceData s (sitePC base 122) .x10 l.workspace.base
  let t123 := advanceData t122 (sitePC base 123) .x11 l.lookup
  let t124 := advanceData t123 (sitePC base 124) .x12 l.view.base
  called t124 (childPC base .insert) (sitePC base 125)

theorem send_insert {l : Layout} {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 121))
    (work : s.regs.get? .x26 = some l.workspace.base)
    (row : s.regs.get? .x19 = some l.lookup)
    (buffer : s.regs.get? .x20 = some l.view.base)
    (aligned : Sail.BitVec.access (childPC base .insert) 0 = 0#1) :
    BodyReplay base stop s (insertTrace base) (sendInsert l base s) ∧
    Kept s (sendInsert l base s) := by
  let t122 := advanceData s (sitePC base 122) .x10 l.workspace.base
  let t123 := advanceData t122 (sitePC base 123) .x11 l.lookup
  let t124 := advanceData t123 (sitePC base 124) .x12 l.view.base
  have k122 : Kept s t122 := advance_kept (.refl s) _ _ _ rfl
  have k123 : Kept s t123 := advance_kept k122 _ _ _ rfl
  have k124 : Kept s t124 := advance_kept k123 _ _ _ rfl
  have r121 : BodyReplay base stop s [mark base 121] t122 := by
    have reg121_26 : s.regs.get? .x26 = some l.workspace.base := by
      exact work
    have run := move_register (region _ (.refl s) rfl) 121 pc
      (.Regidx 26) (.Regidx 10) l.workspace.base rfl reg121_26
    rw [registerStep,fallPC,pc_add _ 121 122 _ rfl] at run
    exact run
  have r122 : BodyReplay base stop t122 [mark base 122] t123 := by
    have reg122_19 : t122.regs.get? .x19 = some l.lookup := by
      unfold t122
      repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      exact row
    have run := move_register (region _ k122 rfl) 122 (read_put _ _ _)
      (.Regidx 19) (.Regidx 11) l.lookup rfl reg122_19
    rw [registerStep,fallPC,pc_add _ 122 123 _ rfl] at run
    exact run
  have r123 : BodyReplay base stop t123 [mark base 123] t124 := by
    have reg123_20 : t123.regs.get? .x20 = some l.view.base := by
      unfold t123 t122
      repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      exact buffer
    have run := move_register (region _ k123 rfl) 123 (read_put _ _ _)
      (.Regidx 20) (.Regidx 12) l.view.base rfl reg123_20
    rw [registerStep,fallPC,pc_add _ 123 124 _ rfl] at run
    exact run
  have r124 : BodyReplay base stop t124 [mark base 124] (sendInsert l base s) :=
    call (region _ k124 rfl) 124 125 (read_put _ _ _) .insert (-3150) rfl rfl rfl aligned
      (region _ (kept_put k124 .nextPC _ rfl) rfl).compressed
  exact ⟨r121.append (r122.append ((r123.append r124))),
    kept_put (kept_put (kept_put k124 .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

def addTrace (base : Address) :=
  [mark base 125,
   mark base 126,
   mark base 127,
   mark base 128,
   mark base 129,
   mark base 130,
   mark base 131,mark base 132]

def sendAdd (l : Layout) (base : Address) (s : Machine) :=
  let t126 := advanceData s (sitePC base 126) .x10 l.workspace.base
  let t127 := advanceData t126 (sitePC base 127) .x17 4096#64
  let t128 := advanceData t127 (sitePC base 128) .x17 2264#64
  let t129 := advanceData t128 (sitePC base 129) .x11 l.output.base
  let t130 := advanceData t129 (sitePC base 130) .x17 12288#64
  let t131 := advanceData t130 (sitePC base 131) .x17 10688#64
  let t132 := advanceData t131 (sitePC base 132) .x12 l.record.base
  called t132 (childPC base .addNode) (sitePC base 133)

theorem send_add {l : Layout} {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 125))
    (work : s.regs.get? .x26 = some l.workspace.base)
    (aligned : Sail.BitVec.access (childPC base .addNode) 0 = 0#1) :
    BodyReplay base stop s (addTrace base) (sendAdd l base s) ∧
    Kept s (sendAdd l base s) := by
  let t126 := advanceData s (sitePC base 126) .x10 l.workspace.base
  let t127 := advanceData t126 (sitePC base 127) .x17 4096#64
  let t128 := advanceData t127 (sitePC base 128) .x17 2264#64
  let t129 := advanceData t128 (sitePC base 129) .x11 l.output.base
  let t130 := advanceData t129 (sitePC base 130) .x17 12288#64
  let t131 := advanceData t130 (sitePC base 131) .x17 10688#64
  let t132 := advanceData t131 (sitePC base 132) .x12 l.record.base
  have k126 : Kept s t126 := advance_kept (.refl s) _ _ _ rfl
  have k127 : Kept s t127 := advance_kept k126 _ _ _ rfl
  have k128 : Kept s t128 := advance_kept k127 _ _ _ rfl
  have k129 : Kept s t129 := advance_kept k128 _ _ _ rfl
  have k130 : Kept s t130 := advance_kept k129 _ _ _ rfl
  have k131 : Kept s t131 := advance_kept k130 _ _ _ rfl
  have k132 : Kept s t132 := advance_kept k131 _ _ _ rfl
  have r125 : BodyReplay base stop s [mark base 125] t126 := by
    have reg125_26 : s.regs.get? .x26 = some l.workspace.base := by
      exact work
    have run := move_register (region _ (.refl s) rfl) 125 pc
      (.Regidx 26) (.Regidx 10) l.workspace.base rfl reg125_26
    rw [registerStep,fallPC,pc_add _ 125 126 _ rfl] at run
    exact run
  have r126 : BodyReplay base stop t126 [mark base 126] t127 := by
    let z := put (put t126 .nextPC (fallPC base 126)) .x17 4096#64
    have eff : (Discv5.NodeFind.RISCV64.executeScalar (siteAt 126).scalar).run
        (put t126 .nextPC (fallPC base 126)) = .ok (.Retire_Success ()) z := rfl
    have next : z.regs.get? .nextPC = some (fallPC base 126) :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    have run := retire_at (region _ k126 rfl) 126 (read_put _ _ _) eff next
    unfold z at run
    rw [fallPC,pc_add _ 126 127 _ rfl] at run
    exact run
  have r127 : BodyReplay base stop t127 [mark base 127] t128 := by
    have reg127_17 : t127.regs.get? .x17 = some 4096#64 := by
      exact advance_value _ _ _ _ (by decide)
    have run := add_register_immediate (region _ k127 rfl) 127 (read_put _ _ _)
      (.Regidx 17) (.Regidx 17) (-1832) 4096#64 rfl reg127_17
    rw [registerStep,fallPC,pc_add _ 127 128 _ rfl] at run
    exact run
  have r128 : BodyReplay base stop t128 [mark base 128] t129 := by
    have reg128_26 : t128.regs.get? .x26 = some l.workspace.base := by
      unfold t128 t127 t126
      repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      exact work
    have reg128_17 : t128.regs.get? .x17 = some 2264#64 := by
      exact advance_value _ _ _ _ (by decide)
    have run := add_registers (region _ k128 rfl) 128 (read_put _ _ _)
      (.Regidx 17) (.Regidx 26) (.Regidx 11) l.workspace.base 2264#64 rfl reg128_26 reg128_17
    rw [registerStep,fallPC,pc_add _ 128 129 _ rfl] at run
    exact run
  have r129 : BodyReplay base stop t129 [mark base 129] t130 := by
    let z := put (put t129 .nextPC (fallPC base 129)) .x17 12288#64
    have eff : (Discv5.NodeFind.RISCV64.executeScalar (siteAt 129).scalar).run
        (put t129 .nextPC (fallPC base 129)) = .ok (.Retire_Success ()) z := rfl
    have next : z.regs.get? .nextPC = some (fallPC base 129) :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    have run := retire_at (region _ k129 rfl) 129 (read_put _ _ _) eff next
    unfold z at run
    rw [fallPC,pc_add _ 129 130 _ rfl] at run
    exact run
  have r130 : BodyReplay base stop t130 [mark base 130] t131 := by
    have reg130_17 : t130.regs.get? .x17 = some 12288#64 := by
      exact advance_value _ _ _ _ (by decide)
    have run := add_register_immediate (region _ k130 rfl) 130 (read_put _ _ _)
      (.Regidx 17) (.Regidx 17) (-1600) 12288#64 rfl reg130_17
    rw [registerStep,fallPC,pc_add _ 130 131 _ rfl] at run
    exact run
  have r131 : BodyReplay base stop t131 [mark base 131] t132 := by
    have reg131_26 : t131.regs.get? .x26 = some l.workspace.base := by
      unfold t131 t130 t129 t128 t127 t126
      repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      exact work
    have reg131_17 : t131.regs.get? .x17 = some 10688#64 := by
      exact advance_value _ _ _ _ (by decide)
    have run := add_registers (region _ k131 rfl) 131 (read_put _ _ _)
      (.Regidx 17) (.Regidx 26) (.Regidx 12) l.workspace.base 10688#64 rfl reg131_26 reg131_17
    rw [registerStep,fallPC,pc_add _ 131 132 _ rfl] at run
    exact run
  have r132 : BodyReplay base stop t132 [mark base 132] (sendAdd l base s) :=
    call (region _ k132 rfl) 132 133 (read_put _ _ _) .addNode (-5784) rfl rfl rfl aligned
      (region _ (kept_put k132 .nextPC _ rfl) rfl).compressed
  exact ⟨r125.append (r126.append (r127.append (r128.append (r129.append (r130.append ((r131.append r132))))))),
    kept_put (kept_put (kept_put k132 .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

end Discv5.NodesRecord.RISCV64
