import Proofs.Discv5NodeRemoveRISCV64Step

namespace Discv5.Model.NodeRemove.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.StoreBE.RISCV64 (patchRAM)
open Discv5.ENREndpoint.RISCV64 (writeRAM)

theorem Cursor.storeAdvance {place : Placement} {initial s updated : Machine} {base : Address}
    {context table : Region} {site next : Fin 32}
    (start : Cursor place table initial base site s) (env : ReplayEnvironment place initial base context table)
    (handler : (executeScalar (siteAt site).scalar).run (prepared base site s) =
      .ok (.Retire_Success ()) updated)
    (atNext : updated.regs.get? .nextPC = some (sequentialTarget base site))
    (loc : (siteAt site).offset + (siteAt site).encoding.width = (siteAt next).offset)
    (kept : Preserves (prepared base site s) updated)
    (loan : RAMFrame (owned place table) (prepared base site s) updated) :
    let after := put updated .PC (sequentialTarget base site)
    FramedReplay place table base s [observe base (siteAt site) s] after ∧ Cursor place table initial base next after := by
  let after := put updated .PC (sequentialTarget base site)
  have elementary := (prepared_preserves base site s).trans
    (kept.trans (update_preserves updated .PC (sequentialTarget base site) rfl))
  have same : RAMFrame (owned place table) s after := loan
  have replay := fetched_step env site start.frame start.pc handler _ atNext
  refine ⟨.next replay elementary same (.done _), ⟨?_, start.frame.1.trans elementary, start.frame.2.trans same⟩⟩
  rw [read_put, sequential_pc base site next loc]

def storedByte (place : Placement) (base : Address) (site : Fin 32) (s : Machine)
    (a : Address) (v : BitVec 8) : Machine :=
  put (patchRAM (prepared base site s) (place.backing a) v) .PC (sequentialTarget base site)

def storedWord (place : Placement) (base : Address) (site : Fin 32) (s : Machine)
    (a v : Address) : Machine :=
  put (writeRAM (prepared base site s) (place.backing a) 8 v) .PC (sequentialTarget base site)

theorem storeByteStep {place : Placement} {initial s : Machine} {base : Address}
    {context table : Region} {site next : Fin 32}
    (start : Cursor place table initial base site s) (env : ReplayEnvironment place initial base context table)
    (src dst : regidx) (imm : BitVec 12) (value origin : Address)
    (knownValue : (rX_bits src).run (prepared base site s) = .ok value (prepared base site s))
    (knownPtr : (rX_bits dst).run (prepared base site s) = .ok origin (prepared base site s))
    (decoded : (siteAt site).scalar = .STORE (imm, src, dst, 1))
    (loc : (siteAt site).offset + (siteAt site).encoding.width = (siteAt next).offset)
    (covered : table.Contains (origin + imm.signExtend 64)) :
    let t := storedByte place base site s (origin + imm.signExtend 64) (value.setWidth 8)
    FramedReplay place table base s [observe base (siteAt site) s] t ∧ Cursor place table initial base next t := by
  let a := origin + imm.signExtend 64
  let ready := prepared base site s
  have grant := env.platform.storeByte ready (stable_after_prepared start.frame) a covered
  have vm := write_byte_from_register grant dst origin (imm.signExtend 64) knownPtr rfl (value.setWidth 8)
  have executed := run_storeByte src dst imm value knownValue vm
  have retired : (executeScalar (siteAt site).scalar).run ready =
      .ok (.Retire_Success ()) (patchRAM ready (place.backing a) (value.setWidth 8)) := by
    rw [decoded]
    exact executed
  exact start.storeAdvance env retired (read_put _ .nextPC _) loc (patch_kept _ _ _)
    (RAMFrame.insert ⟨a, covered, rfl⟩ _)

theorem storeWordStep {place : Placement} {initial s : Machine} {base : Address}
    {context table : Region} {site next : Fin 32}
    (start : Cursor place table initial base site s) (env : ReplayEnvironment place initial base context table)
    (src dst : regidx) (imm : BitVec 12) (value origin : Address)
    (knownValue : (rX_bits src).run (prepared base site s) = .ok value (prepared base site s))
    (knownPtr : (rX_bits dst).run (prepared base site s) = .ok origin (prepared base site s))
    (decoded : (siteAt site).scalar = .STORE (imm, src, dst, 8))
    (loc : (siteAt site).offset + (siteAt site).encoding.width = (siteAt next).offset)
    (aligned : (origin + imm.signExtend 64).toNat % 8 = 0)
    (covered : Span table (origin + imm.signExtend 64) 8) :
    let t := storedWord place base site s (origin + imm.signExtend 64) value
    FramedReplay place table base s [observe base (siteAt site) s] t ∧ Cursor place table initial base next t := by
  let a := origin + imm.signExtend 64
  let ready := prepared base site s
  have grant := env.platform.storeWord ready (stable_after_prepared start.frame) a aligned covered
  have vm := write_word_from_register grant dst origin (imm.signExtend 64) knownPtr rfl aligned value
  have executed := run_storeWord src dst imm value knownValue vm
  have retired : (executeScalar (siteAt site).scalar).run ready =
      .ok (.Retire_Success ()) (writeRAM ready (place.backing a) 8 value) := by
    rw [decoded]
    exact executed
  have backing (j : Nat) (inside : j < 8) : owned place table (place.backing a + BitVec.ofNat 64 j) :=
    ⟨a + BitVec.ofNat 64 j, covered j inside, env.platform.storeContiguous a aligned covered j inside⟩
  exact start.storeAdvance env retired (read_put _ .nextPC _) loc (word_kept _ _ _) (storeFrame backing)

theorem storedByte_read {place : Placement} {base : Address} (site : Fin 32) (s : Machine)
    (a : Address) (v : BitVec 8) (reg : Register) (notPC : reg ≠ .PC) (notNext : reg ≠ .nextPC) :
    (storedByte place base site s a v).regs.get? reg = s.regs.get? reg := by
  unfold storedByte
  rw [read_put_other _ _ _ _ notPC]
  exact prepared_read base site s reg notNext

theorem storedWord_read {place : Placement} {base : Address} (site : Fin 32) (s : Machine)
    (a v : Address) (reg : Register) (notPC : reg ≠ .PC) (notNext : reg ≠ .nextPC) :
    (storedWord place base site s a v).regs.get? reg = s.regs.get? reg := by
  unfold storedWord
  rw [read_put_other _ _ _ _ notPC]
  exact prepared_read base site s reg notNext

theorem store2 {place : Placement} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment place initial base context table)
    (start : Cursor place table initial base 2 s) (origin : Address)
    (known : s.regs.get? .x11 = some origin)
    (covered : table.Contains (origin + 104#64)) :
    let t := storedByte place base 2 s (origin + 104#64) ((0#64).setWidth 8)
    FramedReplay place table base s [observationAt base (siteAt 2) (some (.write (origin + 104#64) 1))] t ∧
      Cursor place table initial base 3 t := by
  let ready := prepared base 2 s
  have ptr := (prepared_read base 2 s .x11 (by decide)).trans known
  have execute := storeByteStep (next := 3) start env (r 0) (r 11) 104 (0#64)
    origin (read_x0 ready) (read_x11 ready origin ptr) rfl rfl covered
  have event : observe base (siteAt 2) s = observationAt base (siteAt 2) (some (.write (origin + 104#64) 1)) := by
    change observationAt base (siteAt 2) ((s.regs.get? .x11).map (fun p => .write (p + 104#64) 1)) = _
    rw [known]
    rfl
  rw [event] at execute
  exact execute

theorem store26 {place : Placement} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment place initial base context table)
    (start : Cursor place table initial base 26 s) (origin : Address)
    (known : s.regs.get? .x29 = some origin)
    (value : Address) (source : s.regs.get? .x30 = some value)
    (covered : table.Contains (origin + 104#64)) :
    let t := storedByte place base 26 s (origin + 104#64) ((value).setWidth 8)
    FramedReplay place table base s [observationAt base (siteAt 26) (some (.write (origin + 104#64) 1))] t ∧
      Cursor place table initial base 27 t := by
  let ready := prepared base 26 s
  have ptr := (prepared_read base 26 s .x29 (by decide)).trans known
  have sourceKnown := (prepared_read base 26 s .x30 (by decide)).trans source
  have execute := storeByteStep (next := 27) start env (r 30) (r 29) 104 (value)
    origin (read_x30 ready value sourceKnown) (read_x29 ready origin ptr) rfl rfl covered
  have event : observe base (siteAt 26) s = observationAt base (siteAt 26) (some (.write (origin + 104#64) 1)) := by
    change observationAt base (siteAt 26) ((s.regs.get? .x29).map (fun p => .write (p + 104#64) 1)) = _
    rw [known]
    rfl
  rw [event] at execute
  exact execute

theorem store27 {place : Placement} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment place initial base context table)
    (start : Cursor place table initial base 27 s) (origin : Address)
    (known : s.regs.get? .x29 = some origin)
    (covered : table.Contains (origin + 106#64)) :
    let t := storedByte place base 27 s (origin + 106#64) ((0#64).setWidth 8)
    FramedReplay place table base s [observationAt base (siteAt 27) (some (.write (origin + 106#64) 1))] t ∧
      Cursor place table initial base 28 t := by
  let ready := prepared base 27 s
  have ptr := (prepared_read base 27 s .x29 (by decide)).trans known
  have execute := storeByteStep (next := 28) start env (r 0) (r 29) 106 (0#64)
    origin (read_x0 ready) (read_x29 ready origin ptr) rfl rfl covered
  have event : observe base (siteAt 27) s = observationAt base (siteAt 27) (some (.write (origin + 106#64) 1)) := by
    change observationAt base (siteAt 27) ((s.regs.get? .x29).map (fun p => .write (p + 106#64) 1)) = _
    rw [known]
    rfl
  rw [event] at execute
  exact execute

theorem store28 {place : Placement} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment place initial base context table)
    (start : Cursor place table initial base 28 s) (origin : Address)
    (known : s.regs.get? .x29 = some origin)
    (covered : table.Contains (origin + 107#64)) :
    let t := storedByte place base 28 s (origin + 107#64) ((0#64).setWidth 8)
    FramedReplay place table base s [observationAt base (siteAt 28) (some (.write (origin + 107#64) 1))] t ∧
      Cursor place table initial base 29 t := by
  let ready := prepared base 28 s
  have ptr := (prepared_read base 28 s .x29 (by decide)).trans known
  have execute := storeByteStep (next := 29) start env (r 0) (r 29) 107 (0#64)
    origin (read_x0 ready) (read_x29 ready origin ptr) rfl rfl covered
  have event : observe base (siteAt 28) s = observationAt base (siteAt 28) (some (.write (origin + 107#64) 1)) := by
    change observationAt base (siteAt 28) ((s.regs.get? .x29).map (fun p => .write (p + 107#64) 1)) = _
    rw [known]
    rfl
  rw [event] at execute
  exact execute

theorem store30 {place : Placement} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment place initial base context table)
    (start : Cursor place table initial base 30 s) (origin : Address)
    (known : s.regs.get? .x29 = some origin)
    (value : Address) (source : s.regs.get? .x30 = some value)
    (aligned : (origin + 128#64).toNat % 8 = 0)
    (covered : Span table (origin + 128#64) 8) :
    let t := storedWord place base 30 s (origin + 128#64) value
    FramedReplay place table base s [observationAt base (siteAt 30) (some (.write (origin + 128#64) 8))] t ∧
      Cursor place table initial base 31 t := by
  let ready := prepared base 30 s
  have ptr := (prepared_read base 30 s .x29 (by decide)).trans known
  have sourceKnown := (prepared_read base 30 s .x30 (by decide)).trans source
  have execute := storeWordStep (next := 31) start env (r 30) (r 29) 128 (value)
    origin (read_x30 ready value sourceKnown) (read_x29 ready origin ptr) rfl rfl aligned covered
  have event : observe base (siteAt 30) s = observationAt base (siteAt 30) (some (.write (origin + 128#64) 8)) := by
    change observationAt base (siteAt 30) ((s.regs.get? .x29).map (fun p => .write (p + 128#64) 8)) = _
    rw [known]
    rfl
  rw [event] at execute
  exact execute

end Discv5.Model.NodeRemove.RISCV64
