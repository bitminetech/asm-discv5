import Proofs.Discv5SessionPutRISCV64ChildMemory
import Proofs.Discv5SessionFindRISCV64Execute
import Proofs.Discv5ByteEqualRISCV64Execute

namespace Discv5.SessionPut.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.StoreBE.RISCV64 (patchRAM)
open Discv5.SessionFind.RISCV64 (mappedBytes_equal)

def retireAction (width : Nat) (action : SailM ExecutionResult) : SailM Bool := do
  let pc ← get_arch_pc ()
  set_next_pc (pc + BitVec.ofNat 64 width)
  match ← action with
  | .Retire_Success () =>
    tick_pc ()
    pure true
  | _ => pure false

theorem invert_retire {s t : Machine} {pc : Address}
    (width : Nat) (action : SailM ExecutionResult)
    (atPC : s.regs.get? .PC = some pc)
    (run : (retireAction width action).run s = .ok true t) :
    let start := put s .nextPC (pc + BitVec.ofNat 64 width)
    ∃ u next, action.run start = .ok (.Retire_Success ()) u ∧
      u.regs.get? .nextPC = some next ∧ t = put u .PC next := by
  let start := put s .nextPC (pc + BitVec.ofNat 64 width)
  have get_pc : (get_arch_pc ()).run s = .ok pc s := run_read s .PC _ atPC
  simp only [retireAction, run_bind, get_pc, run_next_pc] at run
  rw [show put s .nextPC (pc + BitVec.ofNat 64 width) = start from rfl] at run
  cases step : action.run start with
  | error err u =>
    rw [step] at run
    cases run
  | ok result u =>
    rw [step] at run
    cases result with
    | Retire_Success success =>
      cases success
      dsimp only at run
      obtain ⟨ignored, afterTick, tick, returned⟩ := run_bind_success run
      change EStateM.Result.ok true afterTick = .ok true t at returned
      obtain rfl := (EStateM.Result.ok.inj returned).2
      have first := read_result .nextPC u
      cases nextPc : u.regs.get? .nextPC with
      | none =>
        simp only [tick_pc, run_bind, first, nextPc] at tick
        cases tick
      | some next =>
        have finalTick := run_tick u next nextPc
        rw [finalTick] at tick
        exact ⟨u, next, step, nextPc, (EStateM.Result.ok.inj tick).2.symm⟩
    | _ => simp at run

theorem make_retire {s u : Machine} {pc next : Address} (width : Nat) (action : SailM ExecutionResult)
    (atPC : s.regs.get? .PC = some pc)
    (effect : action.run (put s .nextPC (pc + BitVec.ofNat 64 width)) = .ok (.Retire_Success ()) u)
    (nextPc : u.regs.get? .nextPC = some next) :
    (retireAction width action).run s = .ok true (put u .PC next) := by
  have get_pc : (get_arch_pc ()).run s = .ok pc s := run_read s .PC _ atPC
  simp only [retireAction, run_bind, get_pc, run_next_pc, effect, run_tick _ _ nextPc, run_pure]

theorem fetch_transport {p : Placement} {initial s : Machine} {base phys pc : Address}
    {result : FetchResult} {code : Region}
    (entry : Entry p initial base) (frame : ObserveFrame p initial s)
    (peer : Peer p initial base phys) (value : BitVec 8)
    (knownPC : s.regs.get? .PC = some pc) (even : Sail.BitVec.access pc 0 = 0#1)
    (packet : Span code pc 4)
    (owned : ∀ a, code.Contains a → InputCode base a)
    (read : ∀ {m : Machine}, Discv5.SessionFind.RISCV64.Stable p initial m →
      ∀ addr width, width = 2 ∨ width = 4 → Span code addr width →
        ReadAt (view p m) m addr (p.physical addr) width (.InstructionFetch ()))
    (original : (fetch ()).run s = .ok result s) :
    (fetch ()).run (patchRAM s phys value) = .ok result (patchRAM s phys value) := by
  have lowSpan : Span code pc 2 := fun i hi => packet i (by omega)
  have highSpan : Span code (pc + 2#64) 2 := by
    intro i fits
    rw [BitVec.add_assoc, show 2#64 = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_add]
    exact packet (2 + i) (by omega)
  let half := mappedBytes (view p s) pc 2
  let high := mappedBytes (view p s) (pc + 2#64) 2
  let physical := patchRAM s phys value
  have patchFrame := patch_stable frame.1 peer value
  have lowSame : mappedBytes (view p physical) pc 2 = half :=
    mappedBytes_equal _ _ _ _ (fun i hi => patch_byte value (peer.code _ (owned _ (lowSpan i hi))))
  have highSame : mappedBytes (view p physical) (pc + 2#64) 2 = high :=
    mappedBytes_equal _ _ _ _ (fun i hi => patch_byte value (peer.code _ (owned _ (highSpan i hi))))
  have produce (m : Machine) (stable : Discv5.SessionFind.RISCV64.Stable p initial m)
      (isPC : m.regs.get? .PC = some pc)
      (low : mappedBytes (view p m) pc 2 = half)
      (up : mappedBytes (view p m) (pc + 2#64) 2 = high) :
      (fetch ()).run m = .ok (if isRVC half then .F_RVC half else .F_Base (high ++ half)) m := by
    have one := fetch_bytes_from_RAM pc (read stable pc 2 (.inl rfl) lowSpan).ordinary
    have two := fetch_bytes_from_RAM pc (read stable (pc + 2#64) 2 (.inl rfl) highSpan).ordinary
    have both := fetch_bytes_from_RAM pc (read stable pc 4 (.inr rfl) packet).ordinary
    rw [low] at one
    rw [up] at two
    rw [mappedBytes_four, low, up] at both
    exact fetch_from_granules m pc half high isPC even (entry.platform.profile m stable.1).1
      (fun _ => both) (fun _ => one) (fun _ _ => two)
  have originalShape := (EStateM.Result.ok.inj (original.symm.trans (produce s frame.1 knownPC rfl rfl))).1
  rw [originalShape]
  exact produce physical patchFrame knownPC lowSame highSame

end Discv5.SessionPut.RISCV64
