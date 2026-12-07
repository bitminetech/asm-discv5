import Proofs.Discv5WakeupARM64Stack
import Proofs.Discv5WakeupARM64Invoke

namespace Discv5.Wakeup.ARM64

open Arm64 Discv5.Baseline
open Discv5.Action.ARM64 (sitePC site_advance writeAt load_gpr compare_gpr)
open Discv5.Model.NodeCount.ARM64 (eval_move write_same write_other)
open Discv5.Bucket.ARM64 (Access)
open Discv5.Model.Closer.ARM64 (compareFlags)

def scratchStateField (scratch : Address) : Address := scratch + 8
def pingAddress (state : Address) : Address := state + 160
def refreshAddress (state : Address) : Address := state + 168

def chooseInitial (ping refresh : Address) : Address :=
  if refresh = 0#64 then ping else selectEarlier refresh ping

def initialReadTrace (base scratch state : Address) (refresh : Address) : List Access :=
  [plain base 7, ⟨sitePC base 8, some (scratchStateField scratch, 8), none⟩,
    ⟨sitePC base 9, some (pingAddress state, 8), none⟩, ⟨sitePC base 10, some (refreshAddress state, 8), none⟩,
    plain base 11] ++ if refresh = 0#64 then [] else [plain base 12, plain base 13]

theorem Cursor.load64 {base stop : Address} {s : State} {i j : Site} (cursor : Cursor base stop i s)
    (dst src : BitVec 5) (off : Address)
    (code : instructions[i.val]! = .ldr .W64 .X64 false (.gpr dst) (.Offset (.gpr src) off))
    (next : i.val + 1 = j.val)
    (grant : s.mem.canRead (s.readReg64 (.gpr src) + off) 8 = true) :
    let address := s.readReg64 (.gpr src) + off
    let t := writeAt s dst (s.mem.read64 address) (sitePC base j)
    Replay base stop s [⟨sitePC base i, some (address, 8), none⟩] t ∧ Cursor base stop j t := by
  dsimp only
  have effect : (program base).evalInst instructions[i.val]! s =
      writeAt s dst (s.mem.read64 (s.readReg64 (.gpr src) + off)) (sitePC base j) := by
    rw [code]
    change (Discv5.Action.ARM64.program base).evalInst (.ldr .W64 .X64 false (.gpr dst) (.Offset (.gpr src) off)) s = _
    rw [load_gpr base s dst src off grant]
    change (s.writeReg64 (.gpr dst) _).setPC (s.pc + 4#64) = _
    rw [cursor.here, site_advance, next]
    rfl
  refine ⟨cursor.step effect ?_, cursor.advance rfl rfl rfl⟩
  rw [code]
  change (⟨s.pc, some (s.readReg64 (.gpr src) + off, 8), none⟩ : Access) = _
  rw [cursor.here]

theorem choose_refresh {base stop : Address} {s : State} (cursor : Cursor base stop 11 s) :
    let ping := s.readReg64 (.gpr 20)
    let refresh := s.readReg64 (.gpr 9)
    ∃ t, Replay base stop s ([plain base 11] ++ if refresh = 0#64 then [] else [plain base 12, plain base 13]) t ∧
      Cursor base stop 14 t ∧ t.mem = s.mem ∧ t.readReg64 (.gpr 20) = chooseInitial ping refresh ∧
      t.readReg64 (.gpr 19) = s.readReg64 (.gpr 19) ∧ t.readReg64 (.gpr 28) = s.readReg64 (.gpr 28) ∧ ContextPreserved s t := by
  dsimp only
  let refresh := s.readReg64 (.gpr 9)
  let j : Site := if refresh = 0#64 then 14 else 12
  let branched := s.setPC (sitePC base j)
  have branch : (program base).evalInst instructions[11]! s = branched := by
    change (if s.readReg64 (.gpr 9) == 0#64 then s.setPC (s.pc + 12#64) else s.advancePC) = _
    have forward : sitePC base 11 + 12#64 = sitePC base 14 := by rw [sitePC, BitVec.add_assoc]; rfl
    by_cases zero : refresh = 0#64
    · have test : (s.readReg64 (.gpr 9) == 0#64) = true := beq_iff_eq.mpr zero
      rw [test, if_pos rfl, cursor.here]
      have next : j = 14 := if_pos zero
      exact congrArg s.setPC (forward.trans (congrArg (fun i : Site => sitePC base i) next.symm))
    · have test : (s.readReg64 (.gpr 9) == 0#64) = false := by simpa [beq_iff_eq] using zero
      rw [test]
      change s.setPC (s.pc + 4#64) = branched
      rw [cursor.here]
      have next : j = 12 := if_neg zero
      exact congrArg s.setPC ((site_advance base 11).trans (congrArg (fun i : Site => sitePC base i) next.symm))
  have pre := cursor.step branch (event := plain base 11)
    (by change (⟨s.pc, none, none⟩ : Access) = _; rw [cursor.here]; rfl)
  have bCursor : Cursor base stop j branched := cursor.advance rfl rfl rfl
  by_cases zero : refresh = 0#64
  · have next : j = 14 := if_pos zero
    exact ⟨branched, by simpa only [← show refresh = s.readReg64 (.gpr 9) from rfl, if_pos zero, List.append_nil] using pre,
      next ▸ bCursor, rfl, by change _ = chooseInitial _ refresh; rw [chooseInitial, if_pos zero]; rfl, rfl, rfl, ⟨rfl,rfl,rfl,rfl⟩⟩
  · have next : j = 12 := if_neg zero
    have c12 : Cursor base stop 12 branched := next ▸ bCursor
    let compared := (branched.setPState (compareFlags refresh (s.readReg64 (.gpr 20)))).setPC (sitePC base 13)
    have cmp : (program base).evalInst instructions[12]! branched = compared := by
      change (Discv5.Action.ARM64.program base).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 20) .LSL 0) branched = _
      rw [compare_gpr]
      change (branched.setPState _).setPC (branched.pc + 4#64) = _
      rw [c12.here, site_advance]
      rfl
    have c13 : Cursor base stop 13 compared := c12.advance rfl rfl rfl
    let result := writeAt compared 20 (selectEarlier refresh (s.readReg64 (.gpr 20))) (sitePC base 14)
    have select : (program base).evalInst instructions[13]! compared = result := by
      change (program base).evalInst (.condSelect .W64 .CSEL deadlineReg temporaryReg deadlineReg .CC) compared = _
      rw [eval_select_earlier base compared rfl]
      change (compared.writeReg64 deadlineReg _).setPC (compared.pc + 4#64) = _
      rw [c13.here, site_advance]
      rfl
    have comparedTrace := c12.step cmp (event:=plain base 12)
      (by change (⟨branched.pc, none, none⟩ : Access) = _; rw [c12.here]; rfl)
    have resultTrace := c13.step select (event:=plain base 13) rfl
    refine ⟨result, ?_, c13.advance rfl rfl rfl, rfl, ?_, ?_, ?_, ⟨rfl,rfl,rfl,rfl⟩⟩
    · change Replay base stop s ([plain base 11] ++ if refresh = 0#64 then [] else [plain base 12, plain base 13]) result
      rw [if_neg zero]
      exact pre.append (comparedTrace.append resultTrace)
    · change _ = chooseInitial _ refresh
      rw [chooseInitial, if_neg zero]
      exact write_same compared 20 _ _ (by decide)
    · exact write_other compared 20 19 _ _ (by decide)
    · exact write_other compared 20 28 _ _ (by decide)

theorem read_initial {base stop : Address} {s : State} (cursor : Cursor base stop 7 s)
    (header : s.mem.canRead (scratchStateField (s.readReg64 .x0)) 8 = true)
    (readPing : s.mem.canRead (pingAddress (s.mem.read64 (scratchStateField (s.readReg64 .x0)))) 8 = true)
    (readRefresh : s.mem.canRead (refreshAddress (s.mem.read64 (scratchStateField (s.readReg64 .x0)))) 8 = true) :
    let scratch := s.readReg64 .x0
    let state := s.mem.read64 (scratchStateField scratch)
    let ping := s.mem.read64 (pingAddress state)
    let refresh := s.mem.read64 (refreshAddress state)
    ∃ t, Replay base stop s (initialReadTrace base scratch state refresh) t ∧ Cursor base stop 14 t ∧
      t.mem = s.mem ∧ t.readReg64 (.gpr 19) = state ∧ t.readReg64 (.gpr 28) = scratch ∧
      t.readReg64 (.gpr 20) = chooseInitial ping refresh ∧ ContextPreserved s t := by
  intro scratch state ping refresh
  let a := writeAt s 28 scratch (sitePC base 8)
  let b := writeAt a 19 state (sitePC base 9)
  let c := writeAt b 20 ping (sitePC base 10)
  let d := writeAt c 9 refresh (sitePC base 11)
  have beginMove : (program base).evalInst instructions[7]! s = a := by
    refine (eval_move s 28 0 (by decide)).trans ?_
    change writeAt s 28 scratch (s.pc + 4#64) = a
    rw [cursor.here, site_advance]
    rfl
  have first := cursor.step beginMove (event:=plain base 7)
    (by change (⟨s.pc, none, none⟩ : Access) = _; rw [cursor.here]; rfl)
  have at8 : Cursor base stop 8 a := cursor.advance rfl rfl rfl
  have aScratch : a.readReg64 (.gpr 28) = scratch := write_same s 28 scratch (sitePC base 8) (by decide)
  have loadState : a.mem.canRead (a.readReg64 (.gpr 28) + 8) 8 = true := by
    rw [aScratch]
    exact header
  obtain ⟨aRun, at9⟩ := at8.load64 (j:=9) 19 28 8 rfl rfl loadState
  rw [aScratch] at aRun at9
  change Cursor base stop 9 b at at9
  have bState : b.readReg64 (.gpr 19) = state := write_same a 19 state (sitePC base 9) (by decide)
  have loadPing : b.mem.canRead (b.readReg64 (.gpr 19) + 160) 8 = true := by
    rw [bState]
    exact readPing
  obtain ⟨bRun, at10⟩ := at9.load64 (j:=10) 20 19 160 rfl rfl loadPing
  rw [bState] at bRun at10
  change Cursor base stop 10 c at at10
  have cState : c.readReg64 (.gpr 19) = state :=
    (write_other b 20 19 ping (sitePC base 10) (by decide)).trans bState
  have loadRefresh : c.mem.canRead (c.readReg64 (.gpr 19) + 168) 8 = true := by
    rw [cState]
    exact readRefresh
  obtain ⟨cRun, at11⟩ := at10.load64 (j:=11) 9 19 168 rfl rfl loadRefresh
  rw [cState] at cRun at11
  change Cursor base stop 11 d at at11
  have dState : d.readReg64 (.gpr 19) = state :=
    (write_other c 9 19 refresh (sitePC base 11) (by decide)).trans cState
  have dScratch : d.readReg64 (.gpr 28) = scratch :=
    (write_other c 9 28 refresh (sitePC base 11) (by decide)).trans
      ((write_other b 20 28 ping (sitePC base 10) (by decide)).trans
        ((write_other a 19 28 state (sitePC base 9) (by decide)).trans aScratch))
  have dPing : d.readReg64 (.gpr 20) = ping :=
    (write_other c 9 20 refresh (sitePC base 11) (by decide)).trans
      (write_same b 20 ping (sitePC base 10) (by decide))
  have dRefresh : d.readReg64 (.gpr 9) = refresh :=
    write_same c 9 refresh (sitePC base 11) (by decide)
  obtain ⟨t, tail, done, mem, deadline, stateReg, scratchReg, frame⟩ := choose_refresh at11
  rw [dRefresh] at tail
  rw [dPing, dRefresh] at deadline
  have early : ContextPreserved s d := ⟨rfl,rfl,rfl,rfl⟩
  refine ⟨t, ?_, done, mem, stateReg.trans dState, scratchReg.trans dScratch, deadline, early.trans frame⟩
  exact first.append (aRun.append (bRun.append (cRun.append tail)))

end Discv5.Wakeup.ARM64
