import Proofs.Discv5RLPBytesEthLib
import Proofs.Discv5RLPBytesRISCV64Replay
import Proofs.Discv5ReqidOutRISCV64Prepare
import Proofs.Discv5ReqidOutRISCV64Return
import Proofs.Discv5CopyRISCV64Contract

noncomputable section

namespace Discv5.ReqidOut.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view jump_link)
open Discv5.Model.ByteEqual.RISCV64 (region_contains_offset)
open Discv5.Copy.RISCV64 (outputMemory outputMemory_frame)

set_option maxRecDepth 4096
set_option maxHeartbeats 1400000
set_option linter.unusedSimpArgs false

def childState (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 20 s) .nextPC (target base)) .x1 (resume base)) .PC (target base)

theorem target_nat {p : Placement} {initial : Machine} {base : Address} (entry : Entry p initial base) :
    (target base).toNat = base.toNat - 0x2c60 := BitVec.toNat_sub_of_le entry.calleeBelow

theorem target_align {p : Placement} {initial : Machine} {base : Address} (entry : Entry p initial base) :
    (target base).toNat % 4 = 0 := by
  rw [target_nat entry]
  have below := entry.calleeBelow
  have align := entry.alignment
  omega

theorem child_frame {p : Placement} {initial s : Machine} {base : Address} (c : Cursor p initial base 20 s) :
    Frame p initial (childState base s) :=
  ((((c.frame.put .nextPC _ rfl).put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl)

theorem branch {p : Placement} {initial s : Machine} {base : Address} (entry : Entry p initial base)
    (c : Cursor p initial base 20 s) :
    BodyReplay base (link initial) s [event base 20] (childState base s) := by
  let u := prepared base 20 s
  have frame := c.frame.put .nextPC (sitePC base 20 + 4#64) rfl
  have jump : sitePC base 20 + (-11408#21).signExtend 64 = target base := by
    change base + 48#64 + (-11408#64) = base - 0x2c60#64
    rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rfl
  have back : sitePC base 20 + 4#64 = resume base := by
    change base + 48#64 + 4#64 = base + 52#64
    rw [BitVec.add_assoc]
    rfl
  have aligned : Sail.BitVec.access (target base) 0 = 0#1 := by
    apply halfword_aligned_of_toNat
    have h := target_align entry
    omega
  have pc : u.regs.get? .PC = some (sitePC base 20) := (read_put_other _ _ _ _ (by decide)).trans c.pc
  have next : u.regs.get? .nextPC = some (resume base) :=
    (read_put _ _ _).trans (congrArg some back)
  have native := jump_link (s := u) (-11408#21) _ _ pc next (jump.symm ▸ aligned)
    (entry.platform.profile u frame.stable.1).1
  rw [jump] at native
  exact retire_at entry c.frame (site_mem 20) c.pc native
    ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))

structure ChildArgs (p : Placement) (initial : Machine) (base : Address) (s : Machine) : Prop where
  dest : RLPBytes.RISCV64.pointer (childState base s) = destination initial
  source : RLPBytes.RISCV64.source (childState base s) = RISCV64.source initial
  length : RLPBytes.RISCV64.inputValue (childState base s) = RISCV64.length p initial
  bytes : RLPBytes.RISCV64.dataBytes (layout p) (childState base s) = identifier p initial
  result : RLPBytes.RISCV64.result (layout p) (childState base s) = encoded p initial

theorem child_args {p : Placement} {initial s : Machine} {base : Address} (entry : Entry p initial base)
    (c : Cursor p initial base 20 s) (args : Arguments p initial s) :
    ChildArgs p initial base s := by
  have dest : RLPBytes.RISCV64.pointer (childState base s) = destination initial := by
    change ((childState base s).regs.get? .x10).getD 0 = destination initial
    simp (config := {decide := true}) only [childState, prepared, read_put_other, args.destination, Option.getD_some]
  have src : RLPBytes.RISCV64.source (childState base s) = source initial := by
    change ((childState base s).regs.get? .x11).getD 0 = source initial
    simp (config := {decide := true}) only [childState, prepared, read_put_other, args.source, Option.getD_some]
  have len : RLPBytes.RISCV64.inputValue (childState base s) = length p initial := by
    change ((childState base s).regs.get? .x12).getD 0 = length p initial
    simp (config := {decide := true}) only [childState, prepared, read_put_other, args.length, Option.getD_some]
  have bytes : RLPBytes.RISCV64.dataBytes (layout p) (childState base s) = identifier p initial := by
    unfold RLPBytes.RISCV64.dataBytes
    rw [src, len]
    exact (child_frame c).identifier entry
  exact ⟨dest, src, len, bytes, congrArg RLPBytes.reference bytes⟩

theorem child_in {p : Placement} {initial s : Machine} {base : Address} (args : ChildArgs p initial base s) :
    RLPBytes.RISCV64.input (childState base s) = input p initial := by
  unfold RLPBytes.RISCV64.input input
  rw [args.source, args.length]

theorem child_out {p : Placement} {initial s : Machine} {base : Address} (args : ChildArgs p initial base s) :
    RLPBytes.RISCV64.output (layout p) (childState base s) = output p initial := by
  unfold RLPBytes.RISCV64.output output
  rw [args.dest, args.result]

theorem from_child_kept {s t : Machine} (kept : RLPBytes.RISCV64.Kept s t) : Kept s t := by
  refine ⟨?_, kept.tags, kept.effects, kept.counter, kept.choice⟩
  intro r fixed
  apply kept.protectedRegisters
  cases r <;> simp_all only [volatile, RLPBytes.RISCV64.WritableRegister, Bool.true_eq_false]

theorem child_boundary {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (c : Cursor p initial base 20 s) :
    RLPBytes.RISCV64.LinuxBoundary (layout p) (childState base s) (calleeCode base)
      (input p initial) (output p initial) := by
  let child := childState base s
  have frame := child_frame c
  have stable (t : Machine) (kept : RLPBytes.RISCV64.Kept child t) (ram : RAMFrame p.ordinary child t) :
      Stable p initial t := ⟨frame.stable.1.trans (from_child_kept kept), frame.stable.2.trans ram⟩
  refine {
    user := (frame.stable.1.registers .cur_privilege rfl).trans entry.platform.user
    profile := fun t k => entry.platform.profile t (frame.stable.1.trans (from_child_kept k))
    fetchRAM := fun t k r a w width span => entry.platform.fetchRam t (stable t k r) a w width (.inr span)
    readRAM := fun t k r a span => entry.platform.bytesRam t (stable t k r) a span
    addressUnmasked := fun t k r a span => entry.platform.readAddress t (stable t k r) a (.inl (.inr span))
    dataProfile := fun t k r => entry.platform.dataProfile t (stable t k r)
    storeRAM := fun t k r a span => entry.platform.outputRam t (stable t k r) a span
    execGrant := fun a inCode => entry.platform.execGrant a (.inr inCode)
    readGrant := fun a src => entry.platform.readGrant a (.inl (.inr src))
    writeGrant := entry.platform.outputGrant
    codeOrdinary := fun a inCode => entry.platform.codeOrdinary a (.inr inCode)
    sourceOrdinary := fun a src => entry.platform.inputOrdinary a (.inr src)
    outputOrdinary := entry.platform.outputOrdinary
    disjoint := fun a b code out => entry.platform.separateOutput a b (.inl (.inr code)) out
    separateSource := fun a b src out => entry.platform.separateOutput a b (.inr (.inr src)) out
    distinct := entry.platform.outputDistinct }

theorem childEntry {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (c : Cursor p initial base 20 s) (raw : Arguments p initial s)
    (args : ChildArgs p initial base s) :
    RLPBytes.RISCV64.Entry (layout p) (childState base s) (target base) := by
  let child := childState base s
  have pc : child.regs.get? .PC = some (target base) := read_put _ _ _
  have sp : child.regs.get? .x2 = some (stack initial).base := by
    simp (config := {decide := true}) only [child, childState, prepared, read_put_other, c.stack]
  have back : child.regs.get? .x1 = some (resume base) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have linkEq : RLPBytes.RISCV64.link child = resume base := by
    change (child.regs.get? .x1).getD 0 = _
    rw [back]
    rfl
  have resumeHit : (callerCode base).Contains (resume base) := by
    have h := body_span entry.callerValid (off := 52) (width := 1) (by decide) 0 (by decide)
    simpa only [resume, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using h
  have resumeNat : (resume base).toNat = base.toNat + 52 := by
    have fit := entry.callerValid
    change base.toNat + 84 ≤ 2^64 at fit
    change (base + 52#64).toNat = _
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (by change base.toNat + 52 < 2^64; omega)
  refine {
    pc := pc
    codeAligned := target_align entry
    codeExtent := entry.calleeValid
    inputExtent := ?_
    outputExtent := ?_
    pointerNoWrap := ?_
    loaded := ?_
    pointerValue := ?_
    sourceValue := ?_
    lengthValue := ?_
    stack := ⟨(stack initial).base, sp, ?_⟩
    linkValue := linkEq.symm ▸ back
    linkAligned := ?_
    linkOutside := ?_
    linkExecutable := linkEq.symm ▸ entry.platform.execGrant _ (.inl resumeHit)
    platform := ?_ }
  · rw [child_in args]
    exact input_valid entry
  · rw [child_out args]
    exact Nat.le_of_lt (output_nowrap entry)
  · rw [child_out args]
    exact output_nowrap entry
  · intro i hi
    have fit : i < (calleeCode base).size := by change i < 110 at hi; change i < 112; omega
    have inCode := region_contains_offset (calleeCode base) entry.calleeValid i fit
    exact (code_unchanged entry (child_frame c) (.inr inCode)).trans (entry.calleeLoaded i hi)
  · rw [args.dest]
    simp (config := {decide := true}) only [childState, prepared, read_put_other, raw.destination]
  · rw [args.source]
    simp (config := {decide := true}) only [childState, prepared, read_put_other, raw.source]
  · rw [args.length]
    simp (config := {decide := true}) only [childState, prepared, read_put_other, raw.length]
  · rw [stack_nat entry]
    have aligned := entry.stackAligned
    have lower := entry.stackLower
    omega
  · rw [linkEq, resumeNat]
    have aligned := entry.alignment
    omega
  · rw [linkEq]
    intro inside
    have endBound : (resume base).toNat < (target base).toNat + 112 := inside.2
    rw [resumeNat, target_nat entry] at endBound
    have below := entry.calleeBelow
    omega
  · rw [child_in args, child_out args]
    exact child_boundary entry c

theorem inline_rlp {p : Placement} {initial s t : Machine} {base : Address}
    {trace : List RLPBytes.RISCV64.Access} (entry : Entry p initial base)
    (run : RLPBytes.RISCV64.Retires (layout p) (target base) s trace t)
    (inside : ∀ e ∈ trace, (calleeCode base).Contains e.pc) :
    Replay base (link initial) s (trace.map childAccess) t := by
  induction run with
  | done => exact .done _
  | @next before after final tail site member pc fetched decoded retired _ _ _ ih =>
    let ev := RLPBytes.RISCV64.observe (target base + BitVec.ofNat 64 site.offset) site
      (RLPBytes.RISCV64.source before) (RLPBytes.RISCV64.pointer before)
      (RLPBytes.RISCV64.storeValue before site)
    have code := inside ev List.mem_cons_self
    have away (eq : target base + BitVec.ofNat 64 site.offset = link initial) : False := by
      change (calleeCode base).Contains (target base + BitVec.ofNat 64 site.offset) at code
      exact entry.linkApart.1 (.inr (eq ▸ code))
    have rest := ih (fun e h => inside e (List.mem_cons_of_mem _ h))
    exact .callee site member pc away fetched decoded retired rest

theorem output_byte {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (i : Nat) (hi : i < (encoded p s).length) :
    (output p s).Contains (destination s + BitVec.ofNat 64 i) :=
  region_contains_offset (output p s) (Nat.le_of_lt (output_nowrap entry)) i hi

theorem preserved_spill {p : Placement} {initial s t : Machine} {base : Address}
    (entry : Entry p initial base) (c : Cursor p initial base 20 s)
    (mem : t.mem = (outputMemory (layout p) (childState base s) (destination initial) (encoded p initial)).mem) :
    StackCells p initial t := by
  intro a stackHit
  rw [mem]
  have noAlias (i : Nat) (hi : i < (encoded p initial).length) :
      (p.physical a).toNat ≠ ((layout p).physical (destination initial + BitVec.ofNat 64 i)).toNat := by
    intro eq
    have disjoint := entry.platform.disjoint (destination initial + BitVec.ofNat 64 i) a
      (.inr (.inr (output_byte entry i hi))) stackHit
    exact disjoint (BitVec.eq_of_toNat_eq eq).symm
  rw [outputMemory_frame _ _ _ _ _ noAlias]
  change s.mem[(p.physical a).toNat]? = _
  rw [c.memory]

theorem after_frame {p : Placement} {initial s t : Machine} {base : Address}
    (entry : Entry p initial base) (c : Cursor p initial base 20 s)
    (kept : RLPBytes.RISCV64.Kept (childState base s) t)
    (ram : RAMFrame p.ordinary (childState base s) t)
    (mem : t.mem = (outputMemory (layout p) (childState base s) (destination initial) (encoded p initial)).mem) :
    Frame p initial t := by
  let before := child_frame c
  refine ⟨⟨before.stable.1.trans (from_child_kept kept), before.stable.2.trans ram⟩, ?_⟩
  intro phys outside
  rw [mem]
  rw [outputMemory_frame]
  · exact before.outside _ outside
  · intro i hi eq
    exact outside ⟨destination initial + BitVec.ofNat 64 i, .inr (output_byte entry i hi), BitVec.eq_of_toNat_eq eq⟩

theorem checked_call {p : Placement} {initial s : Machine} {base : Address}
    (callee : RLPBytes.RISCV64.EqualStatement)
    (entry : Entry p initial base) (c : Cursor p initial base 20 s) (raw : Arguments p initial s)
    (args : ChildArgs p initial base s) :
    ∃ t trace, RLPBytes.RISCV64.Completed (layout p) (target base) (childState base s) t trace ∧
      Replay base (link initial) s ([event base 20] ++ trace.map childAccess) t ∧ Frame p initial t ∧
      t.regs.get? .PC = some (resume base) ∧ t.regs.get? .x2 = some (stack initial).base ∧
      t.regs.get? .x10 = some (endPointer (destination initial) (identifier p initial)) ∧
      t.mem = (outputMemory (layout p) (childState base s) (destination initial) (encoded p initial)).mem ∧
      StackCells p initial t ∧ trace.length ≤ 79 + 7 * (length p initial).toNat := by
  let child := childState base s
  have childEntry := childEntry entry c raw args
  obtain ⟨t, trace, completed, budget, _⟩ := callee.termination (layout p) child (target base) childEntry
  obtain ⟨pc, sp, _, kept⟩ := callee.abi (layout p) child (target base) t trace childEntry completed
  obtain ⟨bytes, encodedBytes, write, pointer⟩ := callee.reference (layout p) child (target base) t trace childEntry completed
  have fits : (RLPBytes.RISCV64.dataBytes (layout p) child).length < 2^64 := by
    rw [RLPBytes.RISCV64.data_length (layout p) child]
    exact (RLPBytes.RISCV64.inputValue child).isLt
  have bytesEq : bytes = RLPBytes.RISCV64.result (layout p) child :=
    Except.ok.inj (encodedBytes.symm.trans (Discv5.RLPBytes.ethlib_equivalent _ fits))
  subst bytes
  obtain ⟨granted, _, ram⟩ := callee.memorySafety (layout p) child (target base) t trace childEntry completed
  have run := (branch entry c).raw.append (inline_rlp entry completed.1 (fun ev h => (granted ev h).1))
  have back : RLPBytes.RISCV64.link child = resume base := by
    change (child.regs.get? .x1).getD 0 = resume base
    simp (config := {decide := true}) only [child, childState, read_put_other, read_put, Option.getD_some]
  have initialSP : child.regs.get? .x2 = some (stack initial).base := by
    simp (config := {decide := true}) only [child, childState, prepared, read_put_other, c.stack]
  have finalMem : t.mem = (outputMemory (layout p) child (destination initial) (encoded p initial)).mem := by
    rw [write, args.dest, args.result]
  have result : t.regs.get? .x10 = some (endPointer (destination initial) (identifier p initial)) := by
    rw [pointer]
    change some (RLPBytes.RISCV64.pointer child + BitVec.ofNat 64 (RLPBytes.RISCV64.output (layout p) child).size) = _
    rw [child_out args, args.dest]
    rfl
  have rsp := sp.trans initialSP
  rw [back] at pc
  rw [args.length] at budget
  exact ⟨t, trace, completed, run, after_frame entry c kept ram finalMem, pc, rsp, result, finalMem,
    preserved_spill entry c finalMem, budget⟩

end Discv5.ReqidOut.RISCV64
