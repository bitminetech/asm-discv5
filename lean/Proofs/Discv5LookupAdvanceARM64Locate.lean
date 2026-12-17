import Proofs.Discv5LookupAdvanceARM64Count

namespace Discv5.LookupAdvance.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000


def probe (base q pos : Address) (s : State) :=
  let t := update s 17 112 (sitePC base 26)
  let u := update t 22 (q+pos*112) (sitePC base 27)
  update u 22 (q+pos*112+56) (sitePC base 28)

def probeTrace (base : Address) := [mark base 25,mark base 26,mark base 27]

theorem probe_run {initial s : State} {q pos : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 25 s) (look : s.readReg64 (.gpr 19) = q)
    (idx : s.readReg64 (.gpr 21) = pos) :
    Replay initial.pc (continuation initial) s (probeTrace initial.pc) (probe initial.pc q pos s) ∧
      Cursor initial 28 (probe initial.pc q pos s) := by
  let t := update s 17 112 (sitePC initial.pc 26)
  obtain ⟨a,ct⟩ := cur.reg (j := 26) entry 17 112 rfl rfl rfl
  have op : (program initial.pc).evalInst instructions[26]! t =
      (t.writeReg64 (.gpr 22) (q+pos*112)).advancePC := by
    rw [← look,← idx]
    rfl
  obtain ⟨b,cu⟩ := ct.reg (j := 27) entry 22 _ op rfl rfl
  obtain ⟨c,cv⟩ := cu.reg (j := 28) entry 22 (q+pos*112+56)
    (Discv5.Bucket.ARM64.add_imm initial.pc (update t 22 (q+pos*112) (sitePC initial.pc 27))
      (.gpr 22) (.gpr 22) 56) rfl rfl
  exact ⟨a.append (b.append c),cv⟩

def seek (base q pos : Address) (s : State) :=
  let t := update s 17 112 (sitePC base 39)
  let u := update t 22 (q+pos*112) (sitePC base 40)
  update u 22 (q+pos*112+56) (sitePC base 41)

def seekTrace (base : Address) := [mark base 38,mark base 39,mark base 40]

theorem seek_run {initial s : State} {q pos : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 38 s) (look : s.readReg64 (.gpr 19) = q)
    (idx : s.readReg64 (.gpr 21) = pos) :
    Replay initial.pc (continuation initial) s (seekTrace initial.pc) (seek initial.pc q pos s) ∧
      Cursor initial 41 (seek initial.pc q pos s) := by
  let t := update s 17 112 (sitePC initial.pc 39)
  obtain ⟨a,ct⟩ := cur.reg (j := 39) entry 17 112 rfl rfl rfl
  have op : (program initial.pc).evalInst instructions[39]! t =
      (t.writeReg64 (.gpr 22) (q+pos*112)).advancePC := by
    rw [← look,← idx]
    rfl
  obtain ⟨b,cu⟩ := ct.reg (j := 40) entry 22 _ op rfl rfl
  obtain ⟨c,cv⟩ := cu.reg (j := 41) entry 22 (q+pos*112+56)
    (Discv5.Bucket.ARM64.add_imm initial.pc (update t 22 (q+pos*112) (sitePC initial.pc 40))
      (.gpr 22) (.gpr 22) 56) rfl rfl
  exact ⟨a.append (b.append c),cv⟩

end Discv5.LookupAdvance.ARM64
