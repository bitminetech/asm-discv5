import Proofs.Discv5ShellClockRISCV64LinuxSteps

namespace Discv5.ShellClock.RISCV64.Linux

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (ClockCompletion)

set_option linter.unusedSimpArgs false

theorem RandomReply.status_eq_full (reply : RandomReply) : reply.status = 32#64 ↔ reply.full := by
  cases reply with
  | copied bytes bound =>
    change BitVec.ofNat 64 bytes.length = 32#64 ↔ bytes.length = 32
    constructor
    · intro h
      have h' := congrArg BitVec.toNat h
      have lt : bytes.length < 2^64 := by omega
      simpa [Nat.mod_eq_of_lt lt] using h'
    · intro h
      rw [h]
  | error errno positive bounded partialCopy within =>
    change -(BitVec.ofNat 64 errno) = 32#64 ↔ False
    constructor
    · intro h
      have same : BitVec.ofNat 64 errno = -32#64 := by
        have d := congrArg (fun x : BitVec 64 => -x) h
        simpa [BitVec.neg_neg] using d
      have nat := congrArg BitVec.toNat same
      have lt : errno < 2^64 := by omega
      change (BitVec.ofNat 64 errno).toNat = 18446744073709551584 at nat
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt] at nat
      omega
    · exact False.elim

theorem entropy_in_tick {p : Placement} {initial : Machine} (entry : Entry p initial)
    (j : Nat) (inside : j < 32) :
    (tick (destination initial)).Contains ((entropy (destination initial)).base + BitVec.ofNat 64 j) := by
  change (tick (destination initial)).Contains (destination initial + BitVec.ofNat 64 8 + BitVec.ofNat 64 j)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact offset_in_region entry.tickExtent (by change 8 + j < 40; omega)

theorem random_fold_outside (p : Placement) (buffer : Address) (writes : List (UInt8 × Nat))
    (mem : Std.ExtHashMap Nat (BitVec 8)) (a : Address)
    (outside : ∀ pair ∈ writes, p.backing (buffer + BitVec.ofNat 64 pair.2) ≠ a) :
    (writes.foldl
      (fun current (b, i) => current.insert (p.backing (buffer + BitVec.ofNat 64 i)).toNat b.toBitVec) mem)[a.toNat]? =
      mem[a.toNat]? := by
  induction writes generalizing mem with
  | nil => rfl
  | cons pair tail ih =>
    obtain ⟨b, i⟩ := pair
    simp only [List.foldl_cons]
    rw [ih _ (fun pair member => outside pair (List.mem_cons_of_mem _ member))]
    have distinct : (p.backing (buffer + BitVec.ofNat 64 i)).toNat ≠ a.toNat :=
      fun h => outside (b,i) (List.mem_cons_self ..) (BitVec.eq_of_toNat_eq h)
    simp [Std.ExtHashMap.getElem?_insert, distinct]

theorem completeRandom_frame {p : Placement} {initial s : Machine} (entry : Entry p initial)
    (reply : RandomReply) (resume a : Address)
    (outside : ∀ v, (tick (destination initial)).Contains v → p.backing v ≠ a) :
    (completeRandom p (entropy (destination initial)).base resume reply s).mem[a.toNat]? = s.mem[a.toNat]? := by
  apply random_fold_outside
  rintro ⟨b, i⟩ h
  have pos : reply.bytes[i]? = some b := List.mk_mem_zipIdx_iff_getElem?.mp h
  have fit := (List.getElem?_eq_some_iff.mp pos).1
  exact outside _ (entropy_in_tick entry i (by have := reply.bytesBounded; omega))

theorem completeRandom_stable {p : Placement} {initial s : Machine} (entry : Entry p initial)
    (reply : RandomReply) (resume : Address) :
    Stable p (pc initial) s (completeRandom p (entropy (destination initial)).base resume reply s) := by
  let changed := {s with mem := randomWrites p (entropy (destination initial)).base reply s.mem}
  have keep : Kept s changed := ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
  have result := ((keep.trans (putKeeps changed .x10 reply.status rfl)).trans
    (putKeeps _ .nextPC resume rfl)).trans (putKeeps _ .PC resume rfl)
  refine ⟨⟨result, ?_⟩, ?_⟩
  · intro a metadata
    apply completeRandom_frame entry
    intro v hv eq
    exact metadata (eq ▸ entry.boundary.ordinaryData v (Or.inr (Or.inr hv)))
  · intro v codeLive
    apply completeRandom_frame entry
    intro w owned
    exact entry.boundary.codeSeparate w v (Or.inr (Or.inr owned)) codeLive

theorem random_at {p : Placement} {initial s : Machine} {rf : Registers}
    (entry : Entry p initial) (live : Cursor p initial syscallSlot rf s)
    (number : rf .a7 = 278#64) (pointer : rf .a0 = (entropy (destination initial)).base)
    (size : rf .a1 = 32#64) (flags : rf .a2 = 0#64)
    (clock : ClockCompletion) (random : RandomReply) :
    let resume := sitePC (pc initial) 18
    let before := put s .nextPC (straight (pc initial) syscallSlot)
    let t := completeRandom p (entropy (destination initial)).base resume random before
    Cursor p initial 18 (setReg rf .a0 random.status) t ∧
    Replay p clock random (pc initial) (destination initial) (link initial) s
      [.user (observeRandom (pc initial) (destination initial) random)] t := by
  intro resume before t
  have native := live_fetch entry syscallSlot live.stable live.atPC
  have user : s.regs.get? .cur_privilege = some .User :=
    (live.stable.1.1.registers .cur_privilege rfl).trans entry.boundary.user
  have trapped := Discv5.ShellNow.LinuxRISCV64.prepare_clock_trap s _ user live.atPC
  let written := {before with mem := randomWrites p (entropy (destination initial)).base random before.mem}
  have prior : agrees written rf := putNext_agrees live.known (straight (pc initial) syscallSlot)
  have stable := (live.stable.trans (putStable s .nextPC (straight (pc initial) syscallSlot) rfl)).trans
    (completeRandom_stable entry random resume)
  exact ⟨⟨stable, putPC_agrees (putNext_agrees (agrees_write prior .a0 _) _) _, read_put _ _ _⟩,
    .random live.atPC (live.inside entry) native.1 native.2 trapped (number ▸ live.known .a7)
      (pointer ▸ live.known .a0) (size ▸ live.known .a1) (flags ▸ live.known .a2) (.done _)⟩

theorem random_raw_at {p : Placement} {initial s : Machine} (entry : Entry p initial)
    (live : Stable p (pc initial) initial s) (here : s.regs.get? .PC = some (sitePC (pc initial) syscallSlot))
    (number : s.regs.get? .x17 = some 278#64) (pointer : s.regs.get? .x10 = some (entropy (destination initial)).base)
    (size : s.regs.get? .x11 = some 32#64) (flags : s.regs.get? .x12 = some 0#64)
    (clock : ClockCompletion) (random : RandomReply) :
    let resume := sitePC (pc initial) 18
    let before := put s .nextPC (straight (pc initial) syscallSlot)
    let t := completeRandom p (entropy (destination initial)).base resume random before
    Stable p (pc initial) initial t ∧ t.regs.get? .PC = some resume ∧
    t.regs.get? .x10 = some random.status ∧
    Replay p clock random (pc initial) (destination initial) (link initial) s
      [.user (observeRandom (pc initial) (destination initial) random)] t := by
  intro resume before t
  have native := live_fetch entry syscallSlot live here
  have user : s.regs.get? .cur_privilege = some .User :=
    (live.1.1.registers .cur_privilege rfl).trans entry.boundary.user
  have trapped := Discv5.ShellNow.LinuxRISCV64.prepare_clock_trap s _ user here
  have running : pc s ≠ link initial := by
    have known : pc s = sitePC (pc initial) syscallSlot := by simp [pc, here]
    intro closed
    exact entry.returnOutside (Or.inl ((known.symm.trans closed) ▸
      offset_in_region entry.codeExtent (site_offset syscallSlot)))
  have stable := (live.trans (putStable s .nextPC (straight (pc initial) syscallSlot) rfl)).trans
    (completeRandom_stable entry random resume)
  refine ⟨stable, read_put _ _ _, ?_, .random here running native.1 native.2 trapped number pointer size flags (.done _)⟩
  exact (read_put_other _ .PC .x10 _ (by decide)).trans
    ((read_put_other _ .nextPC .x10 _ (by decide)).trans (read_put _ _ _))

end Discv5.ShellClock.RISCV64.Linux
