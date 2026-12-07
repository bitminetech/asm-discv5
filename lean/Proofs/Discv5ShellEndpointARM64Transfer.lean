import Proofs.Discv5ShellEndpointARM64Step

namespace Discv5.ShellEndpoint.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr.ARM64 (Observation observe store_frame pair_frame SameCells)
open Discv5.ENREndpoint.ARM64 (read32_same read64_same)

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

structure Cursor (profile : Profile) (initial : State) (site : Nat) (current : State) : Prop where
  atSite : current.pc = sitePC initial.pc site
  live : current.status = .Running
  frame : RawFrame (output initial) initial.mem current.mem

abbrev Cursor.state {profile : Profile} {initial current : State} {site : Nat}
    (_ : Cursor profile initial site current) : State := current

def plain (s : State) (i : Nat) : Observation := ⟨sitePC s.pc i, none, none⟩
def reading (s : State) (i offset width : Nat) : Observation :=
  ⟨sitePC s.pc i, some (input s + BitVec.ofNat 64 offset, width), none⟩
def writing (s : State) (i offset width : Nat) : Observation :=
  ⟨sitePC s.pc i, none, some (output s + BitVec.ofNat 64 offset, width)⟩

theorem cursor_mov {profile : Profile} {initial s : State} {site : Nat}
    (entry : Entry profile initial) (cursor : Cursor profile initial site s)
    (width : RegWidth) (r : BitVec 5) (value : BitVec 16) (bound : site < 34)
    (instruction : (instructions profile)[site]! = .moveWide width .MOVZ (.gpr r) value 0) :
    let next := writeAt s r (value.zeroExtend 64) (sitePC initial.pc (site+1))
    Cursor profile initial (site+1) next ∧
    Segment profile initial.pc (continuation initial) s [plain initial site] next := by
  dsimp only
  have advanced : s.pc + 4#64 = sitePC initial.pc (site+1) := by rw [cursor.atSite, site_advance]
  have step : (program profile initial.pc).evalInst (instructions profile)[site]! s =
      writeAt s r (value.zeroExtend 64) (sitePC initial.pc (site+1)) := by
    rw [instruction, ← advanced]
    cases width <;> simp only [Program.evalInst, execInstWithSvc, execMoveWide,
      BitVec.shiftLeft_zero, State.writeReg, State.advancePC, writeAt, State.setPC]
    · have h : ((value.zeroExtend 64).truncate 32).zeroExtend 64 = value.zeroExtend 64 := by simp [BitVec.truncate, BitVec.zeroExtend]
      rw [h]
      rfl
    · rfl
  have edge := retire entry ⟨site, bound⟩ cursor.atSite cursor.live cursor.frame step
  change Segment profile initial.pc (continuation initial) s [observe (instructions profile)[site]! s] _ at edge
  rw [instruction, show observe (.moveWide width .MOVZ (.gpr r) value 0) s = plain initial site
    from congrArg (fun pc => (⟨pc, none, none⟩ : Observation)) cursor.atSite] at edge
  exact ⟨⟨rfl, cursor.live, cursor.frame⟩, edge⟩

theorem cursor_str {profile : Profile} {initial s : State} {site : Nat}
    (entry : Entry profile initial) (cursor : Cursor profile initial site s)
    (width : MemWidth) (r : Reg) (offset : Nat) (bound : site < 34)
    (port : s.readReg64 .x1 = output initial) (fit : offset + width.bytes ≤ 32)
    (instruction : (instructions profile)[site]! =
      .str width r (.Offset .x1 (BitVec.ofNat 64 offset))) :
    let next := memoryAt s (s.mem.writeSized width (output initial + BitVec.ofNat 64 offset) (s.readReg64 r))
      (sitePC initial.pc (site+1))
    Cursor profile initial (site+1) next ∧
      Segment profile initial.pc (continuation initial) s [writing initial site offset width.bytes] next := by
  dsimp only
  have grant := write_slice entry cursor.frame offset width.bytes fit
  have step : (program profile initial.pc).evalInst (instructions profile)[site]! s =
      memoryAt s (s.mem.writeSized width (output initial + BitVec.ofNat 64 offset) (s.readReg64 r))
        (sitePC initial.pc (site+1)) := by
    rw [instruction]
    change (program profile initial.pc).evalInst
      (.str width r (.Offset (.gpr 1) (BitVec.ofNat 64 offset))) s = _
    rw [eval_store _ _ _ _ _ _ _ (port.symm ▸ grant), show s.readReg64 (.gpr 1) = output initial from port,
      cursor.atSite, site_advance]
  have edge := retire entry ⟨site, bound⟩ cursor.atSite cursor.live cursor.frame step
  change Segment profile initial.pc (continuation initial) s [observe (instructions profile)[site]! s] _ at edge
  rw [instruction] at edge
  have event : observe (.str width r (.Offset .x1 (BitVec.ofNat 64 offset))) s =
      writing initial site offset width.bytes := by
    change (⟨s.pc, none, some (s.readReg64 .x1 + BitVec.ofNat 64 offset, width.bytes)⟩ : Observation) = _
    rw [cursor.atSite, port]
    rfl
  rw [event] at edge
  exact ⟨⟨rfl, cursor.live, Discv5.ENREndpoint.ARM64.Frame.trans cursor.frame
    (store_frame _ offset width _ fit)⟩, edge⟩

theorem cursor_ldr32 {profile : Profile} {initial s : State} {site : Nat}
    (entry : Entry profile initial) (cursor : Cursor profile initial site s)
    (r : BitVec 5) (offset : Nat) (bound : site < 34)
    (pointer : s.readReg64 .x0 = input initial) (fit : offset + 4 ≤ 24)
    (instruction : (instructions profile)[site]! =
      .ldr .W32 .W32 false (.gpr r) (.Offset .x0 (BitVec.ofNat 64 offset))) :
    let next := writeAt s r ((initial.mem.read32 (input initial + BitVec.ofNat 64 offset)).zeroExtend 64)
      (sitePC initial.pc (site+1))
    Cursor profile initial (site+1) next ∧
      Segment profile initial.pc (continuation initial) s [reading initial site offset 4] next := by
  dsimp only
  obtain ⟨grant, same⟩ := read_slice entry cursor.frame offset 4 fit
  have step : (program profile initial.pc).evalInst (instructions profile)[site]! s =
      writeAt s r ((initial.mem.read32 (input initial + BitVec.ofNat 64 offset)).zeroExtend 64)
        (sitePC initial.pc (site+1)) := by
    rw [instruction]
    change (program profile initial.pc).evalInst
      (.ldr .W32 .W32 false (.gpr r) (.Offset (.gpr 0) (BitVec.ofNat 64 offset))) s = _
    rw [eval_load32 _ _ _ _ _ _ (pointer.symm ▸ grant),
      show s.readReg64 (.gpr 0) = input initial from pointer,
      read32_same _ same, cursor.atSite, site_advance]
  have edge := retire entry ⟨site, bound⟩ cursor.atSite cursor.live cursor.frame step
  change Segment profile initial.pc (continuation initial) s [observe (instructions profile)[site]! s] _ at edge
  rw [instruction] at edge
  have event : observe (.ldr .W32 .W32 false (.gpr r) (.Offset .x0 (BitVec.ofNat 64 offset))) s =
      reading initial site offset 4 := by
    change (⟨s.pc, some (s.readReg64 .x0 + BitVec.ofNat 64 offset, 4), none⟩ : Observation) = _
    rw [cursor.atSite, pointer]
    rfl
  rw [event] at edge
  exact ⟨⟨rfl, cursor.live, cursor.frame⟩, edge⟩

theorem read16_same {m n : Memory} (a : Address) (same : SameCells m n a 2) :
    m.read16 a = n.read16 a := by
  have one := same 0 (by decide)
  have two := same 1 (by decide)
  change m.cells (a + 0#64) = n.cells (a + 0#64) at one
  change m.cells (a + 1#64) = n.cells (a + 1#64) at two
  unfold Memory.read16 Memory.read8
  rw [one, two]

theorem cursor_ldr16 {profile : Profile} {initial s : State} {site : Nat}
    (entry : Entry profile initial) (cursor : Cursor profile initial site s)
    (r : BitVec 5) (offset : Nat) (bound : site < 34)
    (pointer : s.readReg64 .x0 = input initial) (fit : offset + 2 ≤ 24)
    (instruction : (instructions profile)[site]! =
      .ldr .W32 .H16 false (.gpr r) (.Offset .x0 (BitVec.ofNat 64 offset))) :
    let next := writeAt s r ((initial.mem.read16 (input initial + BitVec.ofNat 64 offset)).zeroExtend 64)
      (sitePC initial.pc (site+1))
    Cursor profile initial (site+1) next ∧
      Segment profile initial.pc (continuation initial) s [reading initial site offset 2] next := by
  dsimp only
  obtain ⟨grant, same⟩ := read_slice entry cursor.frame offset 2 fit
  have step : (program profile initial.pc).evalInst (instructions profile)[site]! s =
      writeAt s r ((initial.mem.read16 (input initial + BitVec.ofNat 64 offset)).zeroExtend 64)
        (sitePC initial.pc (site+1)) := by
    rw [instruction]
    change (program profile initial.pc).evalInst
      (.ldr .W32 .H16 false (.gpr r) (.Offset (.gpr 0) (BitVec.ofNat 64 offset))) s = _
    rw [eval_load16 _ _ _ _ _ _ (pointer.symm ▸ grant),
      show s.readReg64 (.gpr 0) = input initial from pointer,
      read16_same _ same, cursor.atSite, site_advance]
  have edge := retire entry ⟨site, bound⟩ cursor.atSite cursor.live cursor.frame step
  change Segment profile initial.pc (continuation initial) s [observe (instructions profile)[site]! s] _ at edge
  rw [instruction] at edge
  have event : observe (.ldr .W32 .H16 false (.gpr r) (.Offset .x0 (BitVec.ofNat 64 offset))) s =
      reading initial site offset 2 := by
    change (⟨s.pc, some (s.readReg64 .x0 + BitVec.ofNat 64 offset, 2), none⟩ : Observation) = _
    rw [cursor.atSite, pointer]
    rfl
  rw [event] at edge
  exact ⟨⟨rfl, cursor.live, cursor.frame⟩, edge⟩

private theorem read8_same {m n : Memory} (a : Address) (same : SameCells m n a 1) :
    m.read8 a = n.read8 a := by
  have one := same 0 (by decide)
  unfold Memory.read8
  have atAddress : m.cells a = n.cells a := by simpa only [BitVec.add_zero] using one
  rw [atAddress]

theorem cursor_ldr8 {profile : Profile} {initial s : State} {site : Nat}
    (entry : Entry profile initial) (cursor : Cursor profile initial site s)
    (r : BitVec 5) (offset : Nat) (bound : site < 34)
    (pointer : s.readReg64 .x0 = input initial) (fit : offset + 1 ≤ 24)
    (instruction : (instructions profile)[site]! =
      .ldr .W32 .B8 false (.gpr r) (.Offset .x0 (BitVec.ofNat 64 offset))) :
    let next := writeAt s r ((initial.mem.read8 (input initial + BitVec.ofNat 64 offset)).zeroExtend 64)
      (sitePC initial.pc (site+1))
    Cursor profile initial (site+1) next ∧
      Segment profile initial.pc (continuation initial) s [reading initial site offset 1] next := by
  dsimp only
  obtain ⟨grant, same⟩ := read_slice entry cursor.frame offset 1 fit
  have step : (program profile initial.pc).evalInst (instructions profile)[site]! s =
      writeAt s r ((initial.mem.read8 (input initial + BitVec.ofNat 64 offset)).zeroExtend 64)
        (sitePC initial.pc (site+1)) := by
    rw [instruction]
    change (program profile initial.pc).evalInst
      (.ldr .W32 .B8 false (.gpr r) (.Offset (.gpr 0) (BitVec.ofNat 64 offset))) s = _
    rw [eval_load8 _ _ _ _ _ _ (pointer.symm ▸ grant),
      show s.readReg64 (.gpr 0) = input initial from pointer,
      read8_same _ same, cursor.atSite, site_advance]
  have edge := retire entry ⟨site, bound⟩ cursor.atSite cursor.live cursor.frame step
  change Segment profile initial.pc (continuation initial) s [observe (instructions profile)[site]! s] _ at edge
  rw [instruction] at edge
  have event : observe (.ldr .W32 .B8 false (.gpr r) (.Offset .x0 (BitVec.ofNat 64 offset))) s =
      reading initial site offset 1 := by
    change (⟨s.pc, some (s.readReg64 .x0 + BitVec.ofNat 64 offset, 1), none⟩ : Observation) = _
    rw [cursor.atSite, pointer]
    rfl
  rw [event] at edge
  exact ⟨⟨rfl, cursor.live, cursor.frame⟩, edge⟩

theorem cursor_ldr64 {profile : Profile} {initial s : State} {site : Nat}
    (entry : Entry profile initial) (cursor : Cursor profile initial site s)
    (r : BitVec 5) (offset : Nat) (bound : site < 34)
    (pointer : s.readReg64 .x0 = input initial) (fit : offset + 8 ≤ 24)
    (instruction : (instructions profile)[site]! =
      .ldr .W64 .X64 false (.gpr r) (.Offset .x0 (BitVec.ofNat 64 offset))) :
    let next := writeAt s r (initial.mem.read64 (input initial + BitVec.ofNat 64 offset))
      (sitePC initial.pc (site+1))
    Cursor profile initial (site+1) next ∧
      Segment profile initial.pc (continuation initial) s [reading initial site offset 8] next := by
  dsimp only
  obtain ⟨grant, same⟩ := read_slice entry cursor.frame offset 8 fit
  have step : (program profile initial.pc).evalInst (instructions profile)[site]! s =
      writeAt s r (initial.mem.read64 (input initial + BitVec.ofNat 64 offset))
        (sitePC initial.pc (site+1)) := by
    rw [instruction]
    change (program profile initial.pc).evalInst
      (.ldr .W64 .X64 false (.gpr r) (.Offset (.gpr 0) (BitVec.ofNat 64 offset))) s = _
    rw [eval_load64 _ _ _ _ _ _ (pointer.symm ▸ grant),
      show s.readReg64 (.gpr 0) = input initial from pointer,
      read64_same _ same, cursor.atSite, site_advance]
  have edge := retire entry ⟨site, bound⟩ cursor.atSite cursor.live cursor.frame step
  change Segment profile initial.pc (continuation initial) s [observe (instructions profile)[site]! s] _ at edge
  rw [instruction] at edge
  have event : observe (.ldr .W64 .X64 false (.gpr r) (.Offset .x0 (BitVec.ofNat 64 offset))) s =
      reading initial site offset 8 := by
    change (⟨s.pc, some (s.readReg64 .x0 + BitVec.ofNat 64 offset, 8), none⟩ : Observation) = _
    rw [cursor.atSite, pointer]
    rfl
  rw [event] at edge
  exact ⟨⟨rfl, cursor.live, cursor.frame⟩, edge⟩

theorem cursor_return {profile : Profile} {initial s : State} {site : Nat}
    (entry : Entry profile initial) (cursor : Cursor profile initial site s)
    (link : s.readReg64 .lr = continuation initial) (bound : site < 34)
    (instruction : (instructions profile)[site]! = .ret .lr) :
    Segment profile initial.pc (continuation initial) s [plain initial site] (s.setPC (continuation initial)) := by
  have step : (program profile initial.pc).evalInst (instructions profile)[site]! s =
      s.setPC (continuation initial) := by
    rw [instruction]
    change s.setPC (s.readReg64 .lr) = _
    rw [link]
  have edge := retire entry ⟨site, bound⟩ cursor.atSite cursor.live cursor.frame step
  change Segment profile initial.pc (continuation initial) s [observe (instructions profile)[site]! s] _ at edge
  rw [instruction, show observe (.ret .lr) s = plain initial site
    from congrArg (fun pc => (⟨pc, none, none⟩ : Observation)) cursor.atSite] at edge
  exact edge

theorem cursor_ldr_pair {profile : Profile} {initial s : State} {site : Nat}
    (entry : Entry profile initial) (cursor : Cursor profile initial site s)
    (lo hi : BitVec 5) (offset : Nat) (bound : site < 34)
    (pointer : s.readReg64 .x0 = input initial) (fit : offset + 16 ≤ 24)
    (instruction : (instructions profile)[site]! =
      .ldp .W64 false (.gpr lo) (.gpr hi) (.Offset .x0 (BitVec.ofNat 64 offset))) :
    let first := initial.mem.read64 (input initial + BitVec.ofNat 64 offset)
    let second := initial.mem.read64 (input initial + BitVec.ofNat 64 (offset+8))
    let next := writeAt (s.writeReg64 (.gpr lo) first) hi second (sitePC initial.pc (site+1))
    Cursor profile initial (site+1) next ∧
      Segment profile initial.pc (continuation initial) s [reading initial site offset 16] next := by
  dsimp only
  obtain ⟨grant₁, same₁⟩ := read_slice entry cursor.frame offset 8 (by omega)
  obtain ⟨grant₂, same₂⟩ := read_slice entry cursor.frame (offset+8) 8 (by omega)
  have adjacent : ∀ a : Address, a + BitVec.ofNat 64 offset + 8#64 = a + BitVec.ofNat 64 (offset+8) := by
    intro a
    rw [BitVec.add_assoc, show 8#64 = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
  have step : (program profile initial.pc).evalInst (instructions profile)[site]! s =
      writeAt (s.writeReg64 (.gpr lo) (initial.mem.read64 (input initial + BitVec.ofNat 64 offset))) hi
        (initial.mem.read64 (input initial + BitVec.ofNat 64 (offset+8))) (sitePC initial.pc (site+1)) := by
    rw [instruction]
    change (program profile initial.pc).evalInst
      (.ldp .W64 false (.gpr lo) (.gpr hi) (.Offset (.gpr 0) (BitVec.ofNat 64 offset))) s = _
    have in₁ : s.mem.canRead (s.readReg64 (.gpr 0) + BitVec.ofNat 64 offset) 8 = true := pointer.symm ▸ grant₁
    have in₂ : s.mem.canRead (s.readReg64 (.gpr 0) + BitVec.ofNat 64 offset + 8#64) 8 = true := by
      rw [show s.readReg64 (.gpr 0) = input initial from pointer, adjacent]
      exact grant₂
    rw [eval_load_pair _ _ _ _ _ _ _ in₁ in₂,
      show s.readReg64 (.gpr 0) = input initial from pointer, adjacent,
      read64_same _ same₁, read64_same _ same₂, cursor.atSite, site_advance]
  have edge := retire entry ⟨site, bound⟩ cursor.atSite cursor.live cursor.frame step
  change Segment profile initial.pc (continuation initial) s [observe (instructions profile)[site]! s] _ at edge
  rw [instruction] at edge
  have event : observe (.ldp .W64 false (.gpr lo) (.gpr hi) (.Offset .x0 (BitVec.ofNat 64 offset))) s =
      reading initial site offset 16 := by
    change (⟨s.pc, some (s.readReg64 .x0 + BitVec.ofNat 64 offset, 16), none⟩ : Observation) = _
    rw [cursor.atSite, pointer]
    rfl
  rw [event] at edge
  exact ⟨⟨rfl, cursor.live, cursor.frame⟩, edge⟩

theorem cursor_str_pair {profile : Profile} {initial s : State} {site : Nat}
    (entry : Entry profile initial) (cursor : Cursor profile initial site s)
    (lo hi : Reg) (offset : Nat) (bound : site < 34)
    (pointer : s.readReg64 .x1 = output initial) (fit : offset + 16 ≤ 32)
    (instruction : (instructions profile)[site]! = .stp .W64 lo hi (.Offset .x1 (BitVec.ofNat 64 offset))) :
    let m := (s.mem.write64 (output initial + BitVec.ofNat 64 offset) (s.readReg64 lo)).write64
      (output initial + BitVec.ofNat 64 (offset+8)) (s.readReg64 hi)
    let next := memoryAt s m (sitePC initial.pc (site+1))
    Cursor profile initial (site+1) next ∧
      Segment profile initial.pc (continuation initial) s [writing initial site offset 16] next := by
  dsimp only
  have grant₁ := write_slice entry cursor.frame offset 8 (by omega)
  have grant₂ := write_slice entry cursor.frame (offset+8) 8 (by omega)
  have adjacent : ∀ a : Address, a + BitVec.ofNat 64 offset + 8#64 = a + BitVec.ofNat 64 (offset+8) := by
    intro a
    rw [BitVec.add_assoc, show 8#64 = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
  have step : (program profile initial.pc).evalInst (instructions profile)[site]! s =
      memoryAt s ((s.mem.write64 (output initial + BitVec.ofNat 64 offset) (s.readReg64 lo)).write64
        (output initial + BitVec.ofNat 64 (offset+8)) (s.readReg64 hi)) (sitePC initial.pc (site+1)) := by
    rw [instruction]
    change (program profile initial.pc).evalInst (.stp .W64 lo hi (.Offset (.gpr 1) (BitVec.ofNat 64 offset))) s = _
    have in₁ : s.mem.canWrite (s.readReg64 (.gpr 1) + BitVec.ofNat 64 offset) 8 = true := pointer.symm ▸ grant₁
    have in₂ : s.mem.canWrite (s.readReg64 (.gpr 1) + BitVec.ofNat 64 offset + 8#64) 8 = true := by
      rw [show s.readReg64 (.gpr 1) = output initial from pointer, adjacent]
      exact grant₂
    rw [eval_store_pair _ _ _ _ _ _ _ in₁ in₂,
      show s.readReg64 (.gpr 1) = output initial from pointer, adjacent, cursor.atSite, site_advance]
  have edge := retire entry ⟨site, bound⟩ cursor.atSite cursor.live cursor.frame step
  change Segment profile initial.pc (continuation initial) s [observe (instructions profile)[site]! s] _ at edge
  rw [instruction] at edge
  have event : observe (.stp .W64 lo hi (.Offset .x1 (BitVec.ofNat 64 offset))) s =
      writing initial site offset 16 := by
    change (⟨s.pc, none, some (s.readReg64 .x1 + BitVec.ofNat 64 offset, 16)⟩ : Observation) = _
    rw [cursor.atSite, pointer]
    rfl
  rw [event] at edge
  exact ⟨⟨rfl, cursor.live, Discv5.ENREndpoint.ARM64.Frame.trans cursor.frame
    (pair_frame _ offset _ _ fit)⟩, edge⟩

end Discv5.ShellEndpoint.ARM64
