import Proofs.Discv5ActionRISCV64Reserve

noncomputable section

namespace Discv5.Action.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement Access jump_link word_regs put_replace)

set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

theorem add_at {p : Placement} {extent : Nat} {s u : Machine} {base : Address}
    (entry : Entry p extent s base) (frame : Frame p s u) (i : SiteIndex)
    (pc : u.regs.get? .PC = some (sitePC base i)) (lhs rhs dst : Gpr) (a b v : Address)
    (op : (siteAt i).scalar = .RTYPE (.Regidx rhs.number, .Regidx lhs.number, .Regidx dst.number, .ADD))
    (first : lhs.read u = some a) (second : rhs.read u = some b) (value : a + b = v) :
    Replay base (link s) u [observed u (sitePC base i) (siteAt i)] (intoReg base i u dst v) := by
  apply retire_write entry frame i pc
  rw [op]
  let ready := advance base i u
  have effect := add_word (u := ready) lhs rhs dst a b
    ((read_after_advance base i u lhs).trans first) ((read_after_advance base i u rhs).trans second)
  exact effect.trans (congrArg (fun x : Address =>
    EStateM.Result.ok (ExecutionResult.Retire_Success ()) (dst.write ready x)) value)

def firstReserved (p : Placement) (s : Machine) (base : Address) : Machine :=
  intoReg base 24 (afterCapacity p s base) .x20 (buffer p s + 24#64)

def atOutput (p : Placement) (s : Machine) (base : Address) : Machine :=
  intoReg base 25 (firstReserved p s base) .x20 (output p s)

def newCount (p : Placement) (s : Machine) : Address := BitVec.ofNat 64 (used p s + size s)

def readyCount (p : Placement) (s : Machine) (base : Address) : Machine :=
  intoReg base 26 (atOutput p s base) .x5 (newCount p s)

def storedCount (p : Placement) (s : Machine) (base : Address) : Machine :=
  afterStore p base 27 (readyCount p s base) (countField p s) (newCount p s)

def firstArg (p : Placement) (s : Machine) (base : Address) : Machine :=
  intoReg base 28 (storedCount p s base) .x10 (output p s)

def secondArg (p : Placement) (s : Machine) (base : Address) : Machine :=
  intoReg base 29 (firstArg p s base) .x11 (argSize s)

def entered (p : Placement) (s : Machine) (base : Address) : Machine :=
  put (put (put (secondArg p s base) .nextPC (target base)) .x1 (resume base)) .PC (target base)

def reserveTrace (p : Placement) (s : Machine) (base : Address) : List Access :=
  [plain base 24, plain base 25, plain base 26, accessed base 27 (countField p s),
    plain base 28, plain base 29, plain base 30]

private theorem output_sum (p : Placement) (s : Machine) :
    (buffer p s + 24#64) + readWord p s (countField p s) = output p s := by
  unfold output bufferHeader used
  rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_assoc]

private theorem count_sum (p : Placement) (s : Machine) :
    readWord p s (countField p s) + argSize s = newCount p s := by
  simp only [newCount, used, size, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem staged_args (p : Placement) (s : Machine) (base : Address) :
    (.x19 : Gpr).read (afterCapacity p s base) = some (buffer p s) ∧
    (.x5 : Gpr).read (firstReserved p s base) = some (readWord p s (countField p s)) ∧
    (.x18 : Gpr).read (atOutput p s base) = some (argSize s) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [afterCapacity, testState, minusCount, minusHeader, capacityLoaded, countLoaded, intoReg, Gpr.read, Gpr.write, advance]
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact loaded_base p s base
  · simp only [firstReserved, afterCapacity, testState, minusCount, minusHeader, capacityLoaded, countLoaded, intoReg, Gpr.read, Gpr.write, advance]
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact read_put _ _ _
  · simp only [atOutput, firstReserved, afterCapacity, testState, minusCount, minusHeader, capacityLoaded, countLoaded, bufferLoaded, prepArgs,
      intoReg, Gpr.read, Gpr.write, advance]
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact read_put _ _ _

theorem reserve_words {p : Placement} {extent : Nat} {s : Machine} {base : Address}
    (entry : Entry p extent s base) (frame : Frame p s (afterCapacity p s base)) (space : size s ≤ available p s) :
    Replay base (link s) (afterCapacity p s base) [plain base 24, plain base 25, plain base 26] (readyCount p s base) ∧
    Frame p s (readyCount p s base) := by
  let u := afterCapacity p s base
  let a := firstReserved p s base
  let b := atOutput p s base
  have inside : u.regs.get? .PC = some (sitePC base 24) := by
    change (put (put _ .nextPC _) .PC _).regs.get? .PC = _
    rw [read_put, if_neg (Nat.not_lt_of_ge space), address_eq base 23 24 rfl]
  obtain ⟨readBuf, readUsed, readSize⟩ := staged_args p s base
  have first := immediate_at (u := u) entry frame 24 inside .x19 .x20 24 (buffer p s) (buffer p s + 24#64)
    rfl readBuf rfl
  have aFrame := IntoReg.frame frame base 24 .x20 (buffer p s + 24#64) (by decide)
  have ptr : (.x20 : Gpr).read a = some (buffer p s + 24#64) := by
    simp only [a, firstReserved, intoReg, Gpr.read, Gpr.write]
    rw [read_put_other _ _ _ _ (by decide), read_put]
  have pc25 : a.regs.get? .PC = some (sitePC base 25) := (read_put _ .PC (fallPC base 24)).trans (congrArg some (address_eq base 24 25 rfl))
  have second := add_at (u := a) entry aFrame 25 pc25 .x20 .x5 .x20 _ _ (output p s)
    rfl ptr readUsed (output_sum p s)
  have bFrame := IntoReg.frame aFrame base 25 .x20 (output p s) (by decide)
  have count : (.x5 : Gpr).read b = some (readWord p s (countField p s)) := by
    simp only [b, atOutput, intoReg, Gpr.read, Gpr.write, advance]
    rw [read_put_other _ _ _ _ (by decide), read_put_other _ _ _ _ (by decide), read_put_other _ _ _ _ (by decide)]
    exact readUsed
  have pc26 : b.regs.get? .PC = some (sitePC base 26) := (read_put _ .PC (fallPC base 25)).trans (congrArg some (address_eq base 25 26 rfl))
  have third := add_at (u := b) entry bFrame 26 pc26 .x5 .x18 .x5 _ _ (newCount p s)
    rfl count readSize (count_sum p s)
  exact ⟨first.append (second.append third), IntoReg.frame bFrame base 26 .x5 _ (by decide)⟩

theorem ready_count_keeps_base (p : Placement) (s : Machine) (base : Address) :
    (.x19 : Gpr).read (readyCount p s base) = (.x19 : Gpr).read (afterCapacity p s base) := by
  simp only [readyCount, atOutput, firstReserved, intoReg, Gpr.read, Gpr.write, advance]
  repeat rw [read_put_other _ _ _ _ (by decide)]

theorem ready_regs (p : Placement) (s : Machine) (base : Address) :
    (.x19 : Gpr).read (readyCount p s base) = some (buffer p s) ∧
    (.x5 : Gpr).read (readyCount p s base) = some (newCount p s) := by
  refine ⟨(ready_count_keeps_base p s base).trans (staged_args p s base).1, ?_⟩
  simp only [readyCount, intoReg, Gpr.read, Gpr.write]
  rw [read_put_other _ _ _ _ (by decide), read_put]

theorem store_count {p : Placement} {extent : Nat} {s : Machine} {base : Address}
    (entry : Entry p extent s base) (frame : Frame p s (readyCount p s base)) :
    Replay base (link s) (readyCount p s base) [accessed base 27 (countField p s)] (storedCount p s base) ∧
    Frame p s (storedCount p s base) := by
  let u := readyCount p s base
  have here : u.regs.get? .PC = some (sitePC base 27) :=
    (read_put _ .PC (fallPC base 26)).trans (congrArg some (address_eq base 26 27 rfl))
  obtain ⟨ptr, value⟩ := ready_regs p s base
  have step := store_at (u := u) entry frame 27 here .x19 .x5 16 rfl (buffer p s) (countField p s) (newCount p s)
    ptr value rfl (fun j hi => .inr (count_span entry j hi)) (count_aligned entry)
  have source : (u.regs.get? .x19).getD 0 = buffer p s := congrArg (fun x : Option Address => x.getD 0) ptr
  have seen : observed u (sitePC base 27) (siteAt 27) = accessed base 27 (countField p s) := by
    change Discv5.Bucket.RISCV64.observe (sitePC base 27) (siteAt 27) ((u.regs.get? .x19).getD 0 + 16#64) = _
    rw [source]
    rfl
  rwa [seen] at step

theorem stored_args (p : Placement) (s : Machine) (base : Address) :
    (.x20 : Gpr).read (storedCount p s base) = some (output p s) ∧
    (.x18 : Gpr).read (firstArg p s base) = some (argSize s) := by
  constructor
  · simp only [storedCount, afterStore, readyCount, intoReg, advance, atOutput, Gpr.write, Gpr.read]
    rw [read_put_other _ _ _ _ (by decide), word_regs]
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact read_put _ _ _
  · simp only [firstArg, intoReg, storedCount, afterStore, Gpr.write, Gpr.read, advance]
    repeat rw [read_put_other _ _ _ _ (by decide)]
    rw [word_regs]
    simp only [readyCount, intoReg, Gpr.write, advance]
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact (staged_args p s base).2.2

theorem forward_args {p : Placement} {extent : Nat} {s : Machine} {base : Address} (entry : Entry p extent s base)
    (frame : Frame p s (storedCount p s base)) :
    Replay base (link s) (storedCount p s base) [plain base 28, plain base 29] (secondArg p s base) ∧
    Frame p s (secondArg p s base) := by
  let u := storedCount p s base
  let v := firstArg p s base
  have pc28 : u.regs.get? .PC = some (sitePC base 28) :=
    (read_put _ .PC (fallPC base 27)).trans (congrArg some (address_eq base 27 28 rfl))
  have pc29 : v.regs.get? .PC = some (sitePC base 29) :=
    (read_put _ .PC (fallPC base 28)).trans (congrArg some (address_eq base 28 29 rfl))
  obtain ⟨dest, n⟩ := stored_args p s base
  have first := move_at (u := u) entry frame 28 pc28 .x20 .x10 (output p s) rfl dest
  have one := IntoReg.frame frame base 28 .x10 (output p s) (by decide)
  have second := move_at (u := v) entry one 29 pc29 .x18 .x11 (argSize s) rfl n
  exact ⟨first.append second, IntoReg.frame one base 29 .x11 (argSize s) (by decide)⟩

theorem invoke_zero {p : Placement} {extent : Nat} {s : Machine} {base : Address} (entry : Entry p extent s base)
    (frame : Frame p s (secondArg p s base)) :
    Replay base (link s) (secondArg p s base) [plain base 30] (entered p s base) ∧
    Frame p s (entered p s base) := by
  let u := secondArg p s base
  let v := advance base 30 u
  have here : u.regs.get? .PC = some (sitePC base 30) :=
    (read_put _ .PC (fallPC base 29)).trans (congrArg some (address_eq base 29 30 rfl))
  have same : v.regs.get? .PC = some (sitePC base 30) := (read_put_other _ _ _ _ (by decide)).trans here
  have fall : v.regs.get? .nextPC = some (resume base) := by
    change (put u .nextPC (base + 74#64 + 4#64)).regs.get? .nextPC = _
    rw [resume_at_call, read_put]
  have address : sitePC base 30 + (-5610#21).signExtend 64 = target base := target_at_call base
  have aligned : Sail.BitVec.access (sitePC base 30 + (-5610#21).signExtend 64) 0 = 0#1 := by
    rw [address]
    apply halfword_aligned_of_toNat
    have eq : (target base).toNat = base.toNat - 5536 := BitVec.toNat_sub_of_le entry.childBelow
    have baseAligned := entry.alignment
    have lower := entry.childBelow
    rw [eq]
    omega
  have stable := frame.put .nextPC (fallPC base 30) (by decide)
  have trace := jump_link (-5610#21) (sitePC base 30) (resume base) same fall aligned
    (entry.platform.profile v stable.stable.1).1
  have effect : (Discv5.Bucket.RISCV64.executeScalar (siteAt 30).scalar).run v =
      .ok (.Retire_Success ()) (put (put u .nextPC (target base)) .x1 (resume base)) := by
    change (Discv5.Bucket.RISCV64.executeScalar (.JAL (-5610#21, .Regidx 1))).run v = _
    refine trace.trans ?_
    change EStateM.Result.ok (ExecutionResult.Retire_Success ())
      (put (put (put u .nextPC (fallPC base 30)) .nextPC ((sitePC base 30) + (-5610#21).signExtend 64)) .x1 (resume base)) = _
    rw [address, put_replace]
  have next : (put (put u .nextPC (target base)) .x1 (resume base)).regs.get? .nextPC = some (target base) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  exact ⟨retire_at entry frame (site_mem 30) here effect next,
    (((frame.put .nextPC (target base) (by decide)).put .x1 (resume base) (by decide)).put .PC (target base) (by decide))⟩

theorem reserve_action {p : Placement} {extent : Nat} {s : Machine} {base : Address}
    (entry : Entry p extent s base) (frame : Frame p s (afterCapacity p s base)) (space : size s ≤ available p s) :
    Replay base (link s) (afterCapacity p s base) (reserveTrace p s base) (entered p s base) ∧
    Frame p s (entered p s base) := by
  obtain ⟨prepare, beforeStore⟩ := reserve_words entry frame space
  obtain ⟨write, beforeArgs⟩ := store_count entry beforeStore
  obtain ⟨args, beforeCall⟩ := forward_args entry beforeArgs
  obtain ⟨call, callee⟩ := invoke_zero entry beforeCall
  exact ⟨prepare.append (write.append (args.append call)), callee⟩

end Discv5.Action.RISCV64
