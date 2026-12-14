import ImportedProofs.Discv5ENRDecode.ARM64LinkedRLP
import ImportedProofs.Discv5ENRDecode.ARM64RLPReturn
import ImportedProofs.Discv5ENRDecode.ARM64RLPRoot

namespace Discv5.ENRDecode.ARM64

open Arm64 Image
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_read nonvolatile)
open Rlp.Layout Rlp.Reference

set_option maxRecDepth 8192

/-- A successful parser result exposes its actual first row to the ENR list
guard. The loaded arguments are taken from the checked parser's canonical
table, and the ARM64 branch agrees with the root row's kind. -/
theorem continueRLPRoot {base : BitVec 64} {target : Callee → BitVec 64}
    {items : Region} {bytes : ByteArray} {rows : Array Record} {a rState : State}
    {p : Rlp.Baseline.Placement}
    (returned : Rlp.ARM64.returned p a rState)
    (returnPC : p.returnAddress = base + 0x78)
    (scratch : a.readReg64 .x20 + 480 = items.base)
    (status : rState.readReg64 .x0 = 0)
    (layout : ItemsAt rState.mem.read8 items 24 rows)
    (wellFormed : WellFormed rows bytes)
    (loaded : (program base target).CodeLoaded rState.mem)
    (grants : PublishedTable rState.mem items rows) :
    ∃ t, Steps (program base target) rState t ∧ t.mem = rState.mem ∧ t.sp = rState.sp ∧
      t.status = .Running ∧ t.readReg64 .x0 = 4 ∧
      t.readReg64 .x23 = items.base + 24 ∧ t.readReg64 .x24 = BitVec.ofNat 64 rows.size ∧
      t.pc = base + (if (recordAt rows 0).kind = .list then 0xa0 else 0x494) ∧
      (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 22 → t.regs.read r = rState.regs.read r) := by
  obtain ⟨running, pc, _, calleeSaved, _⟩ := returned
  have r20 : rState.readReg64 .x20 = a.readReg64 .x20 :=
    congrFun calleeSaved ⟨2, by decide⟩
  obtain ⟨s, first, mem, sp, live, s0, s20, site, kept⟩ := rlpReturnGate (pc.trans returnPC) running loaded
  rw [if_pos status] at site
  have table : s.readReg64 .x20 + 480 = items.base := by rw [s20, r20, scratch]
  have offset : s.mem.read64 (items.base + 8) = 24 :=
    mem.symm ▸ Rlp.Layout.read_word_at layout.1.2.2.2.2.1
  have count : s.mem.read64 (items.base + 16) = BitVec.ofNat 64 rows.size :=
    mem.symm ▸ Rlp.Layout.read_word_at layout.1.2.2.2.2.2
  have rootFits := wellFormed.nonempty
  have rowRead (i : Nat) (fit : i + 8 ≤ 24 + 32 * rows.size) :
      s.mem.canRead (items.base + BitVec.ofNat 64 i) 8 = true := by
    rw [mem]
    exact published_table_read layout grants i 8 fit
  have kind : s.mem.read64 (items.base + 24) =
      if (recordAt rows 0).kind = .bytes then 1 else 2 := by
    have w := (layout.2 ⟨0, rootFits⟩).1
    have lookup : recordAt rows 0 = rows[0] := by
      simp [recordAt, Array.getElem?_eq_getElem rootFits]
    change WordAt rState.mem.read8 items.base 24 (if rows[0].kind = .bytes then 1 else 2) at w
    rw [← lookup] at w
    change s.mem.read64 (items.base + 24#64) = _
    rw [mem, Rlp.Layout.read_word_at w]
    cases (recordAt rows 0).kind <;> simp
  obtain ⟨t, rest, tm, ts, trun, tx0, rowsPtr, rowsCount, branch, held⟩ :=
    checkRLPRoot site live (mem.symm ▸ loaded)
      (by rw [table]; exact rowRead 8 (by omega))
      (by rw [table]; exact rowRead 16 (by omega))
      (by rw [table, offset]; exact rowRead 24 (by omega))
  rw [table, offset] at rowsPtr branch
  rw [table, count] at rowsCount
  rw [kind] at branch
  refine ⟨t, appendSteps first rest, tm.trans mem, ts.trans sp, trun, tx0.trans s0,
    rowsPtr, rowsCount, ?_, fun r lo hi => (held r lo hi).trans (kept r lo hi)⟩
  cases hk : (recordAt rows 0).kind <;> simpa [hk] using branch

end Discv5.ENRDecode.ARM64
