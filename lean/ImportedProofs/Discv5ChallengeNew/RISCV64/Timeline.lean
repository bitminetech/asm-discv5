import ImportedProofs.Discv5ChallengeNew.RISCV64.FindBlocks

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Baseline (Region)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.NodeFind.RISCV64
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerWrite Populated present_of_view)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {p : Placement} {linked : LinkedImage}
  {s current : CPU} {initial m : RegisterMachine}
open Discv5.Reseed.RISCV64 (SamePermission KeepsEager NativeEffects)
open Discv5.LogDistance.RISCV64 (Site)

abbrev Timeline (layout : TranslatedMemory) (ordinary : Addr → Prop) :=
  Nat → Option (PeerWrite layout ordinary)

/-- Consume one choice of interference immediately before each retirement. -/
def ticks (plan : Timeline layout ordinary) (start : Nat) : Nat → List (Option (PeerWrite layout ordinary))
  | 0 => []
  | n + 1 => plan start :: ticks plan (start + 1) n

variable {plan : Timeline layout ordinary} {start : Nat} {stop : Addr}
  {n out : RegisterMachine} {code more : List instruction}

@[simp] theorem ticks_length (plan : Timeline layout ordinary) (start count : Nat) :
    (ticks plan start count).length = count := by
  induction count generalizing start <;> simp [ticks, *]

theorem ticks_append (plan : Timeline layout ordinary) (start x y : Nat) :
    ticks plan start (x + y) = ticks plan start x ++ ticks plan (start + x) y := by
  induction x generalizing start with
  | zero => simp [ticks]
  | succ x ih =>
    rw [Nat.succ_add, ticks, ticks, ih, List.cons_append, show start + 1 + x = start + (x + 1) by omega]

def ExecutionAt (plan : Timeline layout ordinary) (stop : Addr) (start : Nat)
    (m : RegisterMachine) (code : List instruction) (out : RegisterMachine) :=
  ScopedPrefix layout ordinary stop m (ticks plan start code.length) code out

theorem ExecutionAt.append (first : ExecutionAt plan stop start m code n)
    (second : ExecutionAt plan stop (start + code.length) n more out) :
    ExecutionAt plan stop start m (code ++ more) out := by
  unfold ExecutionAt
  rw [List.length_append, ticks_append]
  exact ScopedPrefix.append first second

def Actual (plan : Timeline layout ordinary) (stop : Addr) (start : Nat)
    (m : RegisterMachine) (code : List instruction) (out : RegisterMachine) :=
  NativePrefix layout ordinary stop m (ticks plan start code.length) code out

theorem Actual.maximal (first : Actual plan stop start m code n)
    (halt : n.regs.get? .PC = some stop) (second : Actual plan stop start m more out)
    (shorter : code.length ≤ more.length) : code = more ∧ n = out := by
  unfold Actual at first second
  have parts := ticks_append plan start code.length (more.length - code.length)
  rw [Nat.add_sub_of_le shorter] at parts
  rw [parts] at second
  obtain ⟨rest, total, after⟩ := first.extend second
  generalize ticks plan (start + code.length) (more.length - code.length) = remaining at after
  cases after with
  | done => exact ⟨by simpa using total.symm, rfl⟩
  | retire running _ _ => exact False.elim (running halt)

theorem Actual.unique (first : Actual plan stop start m code n)
    (left : n.regs.get? .PC = some stop) (second : Actual plan stop start m more out)
    (right : out.regs.get? .PC = some stop) : code = more ∧ n = out := by
  rcases Nat.le_total code.length more.length with h | h
  · exact first.maximal left second h
  · obtain ⟨hc, hn⟩ := second.maximal right first h
    exact ⟨hc.symm, hn.symm⟩

theorem CallerState.blockAt {t : CPU} {obs}
    (before : CallerState layout ordinary linked s initial m current)
    (entry : Entry layout ordinary p linked s initial)
    (path : LocalPath (wrappedAddress linked) current code obs t)
    (next : StageResources linked s t) (plan : Timeline layout ordinary) (start : Nat) :
    ∃ out, ExecutionAt plan (s.reg 1) start m code out ∧
      CallerState layout ordinary linked s initial out t ∧ NativeEffects m out :=
  before.localRun entry path next _ (ticks_length plan start code.length)

theorem CallerState.callAt
    (before : CallerState layout ordinary linked s initial m current)
    (entry : Entry layout ordinary p linked s initial)
    (i : Fin 8) (atSite : current.pc = callPC linked i) (plan : Timeline layout ordinary) (start : Nat) :
    ∃ out, ExecutionAt plan (s.reg 1) start m [(edge i).instr] out ∧
      CallerState layout ordinary linked s initial out (enteredState linked i current) ∧ NativeEffects m out :=
  before.call entry i atSite (plan start)

end Discv5.ChallengeNew.RISCV64
