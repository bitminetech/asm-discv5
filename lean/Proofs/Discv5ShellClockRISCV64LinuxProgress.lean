import Proofs.Discv5ShellClockRISCV64LinuxMemory

namespace Discv5.ShellClock.RISCV64.Linux

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ENREndpoint.RISCV64 (writeRAM)

set_option linter.unusedSimpArgs false

theorem plain_at {p : Placement} {initial s after : Machine} (e : Entry p initial)
    (clock : Discv5.ShellNow.LinuxRISCV64.ClockCompletion) (random : RandomReply)
    (i : Slot) (localStep : i ≠ nestedSlot ∧ i ≠ syscallSlot)
    (live : Stable p (pc initial) initial s) (here : s.regs.get? .PC = some (sitePC (pc initial) i))
    (target : Address)
    (effect : (executeScalar (siteAt i).scalar).run (put s .nextPC (straight (pc initial) i)) =
      .ok (.Retire_Success ()) after) (next : after.regs.get? .nextPC = some target) :
    Replay p clock random (pc initial) (destination initial) (link initial) s
      [.user (observed (pc initial) i s)] (put after .PC target) := by
  have native := live_fetch e i live here
  have running : pc s ≠ link initial := by
    intro stop
    have same : pc s = sitePC (pc initial) i := by simp [pc, here]
    exact e.returnOutside (Or.inl ((same.symm.trans stop) ▸ Discv5.RISCV64.LinkedFetch.offset_in_region e.codeExtent (site_offset i)))
  exact .next i localStep here running native.1 native.2 (retire_at (pc initial) i target here effect next) (.done _)

theorem reg_at {p : Placement} {initial s : Machine} (e : Entry p initial)
    (clock : Discv5.ShellNow.LinuxRISCV64.ClockCompletion) (random : RandomReply)
    (i j : Slot) (localStep : i ≠ nestedSlot ∧ i ≠ syscallSlot)
    (live : Stable p (pc initial) initial s) (here : s.regs.get? .PC = some (sitePC (pc initial) i))
    (edge : straight (pc initial) i = sitePC (pc initial) j) (dst : GPR) (value : Address)
    (effect : (executeScalar (siteAt i).scalar).run (put s .nextPC (straight (pc initial) i)) =
      .ok (.Retire_Success ()) (dst.write (put s .nextPC (straight (pc initial) i)) value)) :
    let t := put (dst.write (put s .nextPC (straight (pc initial) i)) value) .PC (sitePC (pc initial) j)
    Stable p (pc initial) initial t ∧ t.regs.get? .PC = some (sitePC (pc initial) j) ∧ t.mem = s.mem ∧
    Replay p clock random (pc initial) (destination initial) (link initial) s
      [.user (observed (pc initial) i s)] t := by
  intro t
  let stage := put s .nextPC (straight (pc initial) i)
  let written := dst.write stage value
  have next : written.regs.get? .nextPC = some (sitePC (pc initial) j) :=
    (dst.write_next stage value).trans ((read_put _ _ _).trans (congrArg some edge))
  exact ⟨((live.trans (putStable s .nextPC _ rfl)).trans
      (stable_same (dst.write_keeps stage value) (dst.write_mem stage value))).trans
      (putStable written .PC _ rfl),
    read_put _ _ _, dst.write_mem stage value, plain_at e clock random i localStep live here _ effect next⟩

theorem store_at {p : Placement} {initial s : Machine} (e : Entry p initial)
    (clock : Discv5.ShellNow.LinuxRISCV64.ClockCompletion) (random : RandomReply)
    (i j : Slot) (localStep : i ≠ nestedSlot ∧ i ≠ syscallSlot)
    (live : Stable p (pc initial) initial s) (here : s.regs.get? .PC = some (sitePC (pc initial) i))
    (edge : straight (pc initial) i = sitePC (pc initial) j)
    (src dst : GPR) (value origin : Address) (imm : BitVec 12)
    (opcode : (siteAt i).scalar = .STORE (imm, .Regidx src.number, .Regidx dst.number, 8))
    (knownSrc : src.read (put s .nextPC (straight (pc initial) i)) = some value)
    (knownDst : dst.read (put s .nextPC (straight (pc initial) i)) = some origin)
    (loan : Span (frame (sp initial)) (origin + imm.signExtend 64) 8 ∨
      Span (tick (destination initial)) (origin + imm.signExtend 64) 8)
    (aligned : (origin + imm.signExtend 64).toNat % 8 = 0) :
    let written := writeRAM (put s .nextPC (straight (pc initial) i))
      (p.backing (origin + imm.signExtend 64)) 8 value
    let t := put written .PC (sitePC (pc initial) j)
    Stable p (pc initial) initial t ∧ t.regs.get? .PC = some (sitePC (pc initial) j) ∧
    Replay p clock random (pc initial) (destination initial) (link initial) s
      [.user (observed (pc initial) i s)] t := by
  intro written t
  let before := put s .nextPC (straight (pc initial) i)
  have prepared := live.trans (putStable s .nextPC (straight (pc initial) i) rfl)
  have eff := run_store e prepared src dst value origin imm knownSrc knownDst loan aligned
  have effect : (executeScalar (siteAt i).scalar).run before = .ok (.Retire_Success ()) written := by
    rw [opcode]
    exact eff
  have next : written.regs.get? .nextPC = some (sitePC (pc initial) j) :=
    (read_put _ _ _).trans (congrArg some edge)
  exact ⟨(prepared.trans (writeStable e (origin + imm.signExtend 64) value loan aligned)).trans
    (putStable written .PC _ rfl), read_put _ _ _,
    plain_at e clock random i localStep live here _ effect next⟩

theorem cursorReg_at {p : Placement} {initial s : Machine} (e : Entry p initial)
    (clock : Discv5.ShellNow.LinuxRISCV64.ClockCompletion) (random : RandomReply)
    (i j : Slot) (localStep : i ≠ nestedSlot ∧ i ≠ syscallSlot) (rf : Registers)
    (live : Cursor p initial i rf s)
    (edge : straight (pc initial) i = sitePC (pc initial) j) (dst : GPR) (value : Address)
    (effect : (executeScalar (siteAt i).scalar).run (put s .nextPC (straight (pc initial) i)) =
      .ok (.Retire_Success ()) (dst.write (put s .nextPC (straight (pc initial) i)) value)) :
    let t := put (dst.write (put s .nextPC (straight (pc initial) i)) value) .PC (sitePC (pc initial) j)
    Cursor p initial j (setReg rf dst value) t ∧ t.mem = s.mem ∧
    Replay p clock random (pc initial) (destination initial) (link initial) s
      [.user (observed (pc initial) i s)] t := by
  intro t
  obtain ⟨stable, here, memory, replay⟩ :=
    reg_at e clock random i j localStep live.stable live.atPC edge dst value effect
  exact ⟨⟨stable, putPC_agrees (agrees_write (putNext_agrees live.known _) dst value) _, here⟩, memory, replay⟩

end Discv5.ShellClock.RISCV64.Linux
