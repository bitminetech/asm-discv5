import Proofs.Discv5NodesRecordRISCV64Fill

namespace Discv5.NodesRecord.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.Bucket.RISCV64 (advanceData)
open Discv5.SetEndpoint.RISCV64 (decodeGPR read_gpr_known decodeGPR_put_pc assignGPR
  assignGPR_nextPC assignGPR_run load_word_result word_vmem_from_RAM branchTaken)

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem subtract_registers {p : Placement} {t : Machine} {base stop : Address}
    (entry : Ready p t base stop)
    (i : SiteIndex) (pc : t.regs.get? .PC = some (sitePC base i))
    (rhs lhs dst : regidx) (left right : Address)
    (op : (siteAt i).scalar = .RTYPE (rhs, lhs, dst, .SUB))
    (knownLeft : decodeGPR t lhs = some left) (knownRight : decodeGPR t rhs = some right) :
    BodyReplay base stop t [observed t (sitePC base i) (siteAt i)] (registerStep base i t dst (left - right)) := by
  let prepared := put t .nextPC (fallPC base i)
  let update := assignGPR prepared dst (left - right)
  have l := read_gpr_known prepared lhs left ((decodeGPR_put_pc _ _ _).trans knownLeft)
  have r := read_gpr_known prepared rhs right ((decodeGPR_put_pc _ _ _).trans knownRight)
  have run : (Discv5.NodeFind.RISCV64.executeScalar (siteAt i).scalar).run prepared =
      .ok (.Retire_Success ()) update := by
    rw [op]
    change (execute_RTYPE rhs lhs dst .SUB).run prepared = _
    simp only [execute_RTYPE,run_bind,run_pure,l,r,assignGPR_run,RETIRE_SUCCESS,update]
  exact retire_at entry i pc run ((assignGPR_nextPC _ _ _).trans (read_put _ _ _))

def handoffTrace (base item : Address) : List Access :=
  [observe (sitePC base 40) (siteAt 40) (item+8#64),
   mark base 41,
   mark base 42,
   mark base 43,
   mark base 44,
   mark base 45,
   mark base 46,
   mark base 47,mark base 48]

def handoff (s : Machine) (base work record offset width size : Address) :=
  let t41 := advanceData s (sitePC base 41) .x11 offset
  let t42 := advanceData t41 (sitePC base 42) .x17 8192#64
  let t43 := advanceData t42 (sitePC base 43) .x17 9408#64
  let t44 := advanceData t43 (sitePC base 44) .x11 (offset+9408#64)
  let t45 := advanceData t44 (sitePC base 45) .x11 (offset+9408#64+work)
  let t46 := advanceData t45 (sitePC base 46) .x11 (offset+9408#64+work-width)
  let t47 := advanceData t46 (sitePC base 47) .x10 (record+24#64)
  let t48 := advanceData t47 (sitePC base 48) .x12 size
  called t48 (childPC base .copy) (sitePC base 49)

theorem handoff_run {l : Layout} {p : Placement} {entryState s : Machine} {base stop : Address}
    (h : HeaderAccess l p entryState base stop) (start : Staged l p entryState s)
    (pc : s.regs.get? .PC = some (sitePC base 40))
    {item work record offset width size : Address}
    (arg : s.regs.get? .x9 = some item) (workspace : s.regs.get? .x26 = some work)
    (recBase : s.regs.get? .x20 = some record) (len : s.regs.get? .x22 = some size)
    (pre : s.regs.get? .x21 = some width)
    (grant : WordRead p (put s .nextPC (fallPC base 40)) (item+8#64))
    (data : mappedBytes (view p s) (item+8#64) 8 = offset)
    (aligned : Sail.BitVec.access (childPC base .copy) 0 = 0#1) :
    BodyReplay base stop s (handoffTrace base item) (handoff s base work record offset width size) ∧
    Staged l p entryState (handoff s base work record offset width size) := by
  let t41 := advanceData s (sitePC base 41) .x11 offset
  let t42 := advanceData t41 (sitePC base 42) .x17 8192#64
  let t43 := advanceData t42 (sitePC base 43) .x17 9408#64
  let t44 := advanceData t43 (sitePC base 44) .x11 (offset+9408#64)
  let t45 := advanceData t44 (sitePC base 45) .x11 (offset+9408#64+work)
  let t46 := advanceData t45 (sitePC base 46) .x11 (offset+9408#64+work-width)
  let t47 := advanceData t46 (sitePC base 47) .x10 (record+24#64)
  let t48 := advanceData t47 (sitePC base 48) .x12 size
  have k41 : Staged l p entryState t41 := start.advance _ _ _ rfl
  have k42 : Staged l p entryState t42 := k41.advance _ _ _ rfl
  have k43 : Staged l p entryState t43 := k42.advance _ _ _ rfl
  have k44 : Staged l p entryState t44 := k43.advance _ _ _ rfl
  have k45 : Staged l p entryState t45 := k44.advance _ _ _ rfl
  have k46 : Staged l p entryState t46 := k45.advance _ _ _ rfl
  have k47 : Staged l p entryState t47 := k46.advance _ _ _ rfl
  have k48 : Staged l p entryState t48 := k47.advance _ _ _ rfl
  have r40 : BodyReplay base stop s [observe (sitePC base 40) (siteAt 40) (item+8#64)] t41 := by
    have run := load_dword (h.region _ start) 40 pc (.Regidx 9) (.Regidx 11) 8 item rfl arg grant
    have load : mappedBytes (view p s) (item+(8 : BitVec 12).signExtend 64) 8 = offset := data
    have addr : effectiveAddress s (siteAt 40) = item+8#64 := by
      change (s.regs.get? .x9).getD 0 + (8 : BitVec 12).signExtend 64 = _
      rw [arg]; rfl
    dsimp only at run
    rw [observed,addr,load] at run
    rw [registerStep,fallPC,pc_add _ 40 41 _ rfl] at run
    exact run
  have r41 : BodyReplay base stop t41 [mark base 41] t42 := by
    let z := put (put t41 .nextPC (fallPC base 41)) .x17 8192#64
    have eff : (Discv5.NodeFind.RISCV64.executeScalar (siteAt 41).scalar).run
        (put t41 .nextPC (fallPC base 41)) = .ok (.Retire_Success ()) z := rfl
    have next : z.regs.get? .nextPC = some (fallPC base 41) :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    have run := retire_at (h.region _ k41) 41 (read_put _ _ _) eff next
    unfold z at run
    rw [fallPC,pc_add _ 41 42 _ rfl] at run
    exact run
  have r42 : BodyReplay base stop t42 [mark base 42] t43 := by
    have reg42_17 : t42.regs.get? .x17 = some 8192#64 := by
      exact advance_value _ _ _ _ (by decide)
    have run := add_register_immediate (h.region _ k42) 42 (read_put _ _ _)
      (.Regidx 17) (.Regidx 17) 1216 8192#64 rfl reg42_17
    rw [registerStep,fallPC,pc_add _ 42 43 _ rfl] at run
    exact run
  have r43 : BodyReplay base stop t43 [mark base 43] t44 := by
    have reg43_11 : t43.regs.get? .x11 = some offset := by
      unfold t43 t42
      repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      exact advance_value _ _ _ _ (by decide)
    have reg43_17 : t43.regs.get? .x17 = some 9408#64 := by
      exact advance_value _ _ _ _ (by decide)
    have run := add_registers (h.region _ k43) 43 (read_put _ _ _)
      (.Regidx 17) (.Regidx 11) (.Regidx 11) offset 9408#64 rfl reg43_11 reg43_17
    rw [registerStep,fallPC,pc_add _ 43 44 _ rfl] at run
    exact run
  have r44 : BodyReplay base stop t44 [mark base 44] t45 := by
    have reg44_11 : t44.regs.get? .x11 = some (offset+9408#64) := by
      exact advance_value _ _ _ _ (by decide)
    have reg44_26 : t44.regs.get? .x26 = some work := by
      unfold t44 t43 t42 t41
      repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      exact workspace
    have run := add_registers (h.region _ k44) 44 (read_put _ _ _)
      (.Regidx 26) (.Regidx 11) (.Regidx 11) (offset+9408#64) work rfl reg44_11 reg44_26
    rw [registerStep,fallPC,pc_add _ 44 45 _ rfl] at run
    exact run
  have r45 : BodyReplay base stop t45 [mark base 45] t46 := by
    have reg45_11 : t45.regs.get? .x11 = some (offset+9408#64+work) := by
      exact advance_value _ _ _ _ (by decide)
    have reg45_21 : t45.regs.get? .x21 = some width := by
      unfold t45 t44 t43 t42 t41
      repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      exact pre
    have run := subtract_registers (h.region _ k45) 45 (read_put _ _ _)
      (.Regidx 21) (.Regidx 11) (.Regidx 11) (offset+9408#64+work) width rfl reg45_11 reg45_21
    rw [registerStep,fallPC,pc_add _ 45 46 _ rfl] at run
    exact run
  have r46 : BodyReplay base stop t46 [mark base 46] t47 := by
    have reg46_20 : t46.regs.get? .x20 = some record := by
      unfold t46 t45 t44 t43 t42 t41
      repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      exact recBase
    have run := add_register_immediate (h.region _ k46) 46 (read_put _ _ _)
      (.Regidx 20) (.Regidx 10) 24 record rfl reg46_20
    rw [registerStep,fallPC,pc_add _ 46 47 _ rfl] at run
    exact run
  have r47 : BodyReplay base stop t47 [mark base 47] t48 := by
    have reg47_22 : t47.regs.get? .x22 = some size := by
      unfold t47 t46 t45 t44 t43 t42 t41
      repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      exact len
    have run := move_register (h.region _ k47) 47 (read_put _ _ _)
      (.Regidx 22) (.Regidx 12) size rfl reg47_22
    rw [registerStep,fallPC,pc_add _ 47 48 _ rfl] at run
    exact run
  have r48 : BodyReplay base stop t48 [mark base 48] (handoff s base work record offset width size) :=
    call (h.region _ k48) 48 49 (read_put _ _ _) .copy (-13174) rfl rfl rfl aligned
      (h.region _ (k48.putReg .nextPC _ rfl)).compressed
  exact ⟨r40.append (r41.append (r42.append (r43.append (r44.append
    (r45.append (r46.append (r47.append r48))))))),
    ((k48.putReg .nextPC _ rfl).putReg .x1 _ rfl).putReg .PC _ rfl⟩

end Discv5.NodesRecord.RISCV64
