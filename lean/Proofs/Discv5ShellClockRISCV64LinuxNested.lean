import Proofs.Discv5ShellClockRISCV64LinuxSteps

import Proofs.Discv5ShellNowLinuxRISCV64Determinism

namespace Discv5.ShellClock.RISCV64.Linux

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (ClockCompletion)

set_option linter.unusedSimpArgs false

theorem nestedBaseNat {p : Placement} {s : Machine} (entry : Entry p s) :
    (nestedBase (pc s)).toNat = (pc s).toNat - 64 := by
  apply BitVec.toNat_sub_of_le
  exact entry.codeRoom

theorem frameBaseNat {p : Placement} {s : Machine} (entry : Entry p s) :
    (frame (sp s)).base.toNat = (sp s).toNat - 64 := by
  show ((sp s) - 64#64).toNat = (sp s).toNat - 64
  apply BitVec.toNat_sub_of_le
  change 64 ≤ (sp s).toNat
  have := entry.stackRoom
  omega

theorem nested_target (base : Address) :
    sitePC base nestedSlot + (-84 : BitVec 21).signExtend 64 = nestedBase base := by
  change base + 20#64 + (0xffffffffffffffac#64) = base - 64#64
  rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]
  rfl

private theorem liftKept {s t : Machine} (kept : Discv5.ShellNow.LinuxRISCV64.Kept s t) : Kept s t := by
  refine ⟨?_, kept.tags, kept.output, kept.counter, kept.choice⟩
  intro r unchanged
  apply kept.registers
  cases r <;> simp_all [volatile, Discv5.ShellNow.LinuxRISCV64.volatile]

private theorem nestedCPU {p : Placement} {s t u : Machine}
    (live : CPUStable p s t) (child : Discv5.ShellNow.LinuxRISCV64.Stable (nestedPlacement p) (pc t) t u) :
    CPUStable p s u :=
  ⟨live.1.trans (liftKept child.1), live.2.trans child.2.1⟩

/-- Invoke the clock adapter with the 16 bytes below the suspended
caller's 64-byte frame. The two models share the physical backing and
the stable translation metadata. -/
theorem nested_entry {p : Placement} {initial linked : Machine} (entry : Entry p initial)
    (live : Stable p (pc initial) initial linked)
    (atPC : linked.regs.get? .PC = some (nestedBase (pc initial)))
    (atSP : linked.regs.get? .x2 = some (frame (sp initial)).base)
    (returnAddress : linked.regs.get? .x1 = some (sitePC (pc initial) 11))
    (full : ∃ rf, Discv5.ShellNow.LinuxRISCV64.agrees linked rf) :
    Discv5.ShellNow.LinuxRISCV64.Entry (nestedPlacement p) linked := by
  have base : Discv5.ShellNow.LinuxRISCV64.pc linked = nestedBase (pc initial) := by
    simp [Discv5.ShellNow.LinuxRISCV64.pc, atPC]
  have incomingSP : Discv5.ShellNow.LinuxRISCV64.sp linked = (frame (sp initial)).base := by
    simp [Discv5.ShellNow.LinuxRISCV64.sp, atSP]
  have returnPC : Discv5.ShellNow.LinuxRISCV64.link linked = sitePC (pc initial) 11 := by
    simp [Discv5.ShellNow.LinuxRISCV64.link, returnAddress]
  have codeEq : Discv5.ShellNow.LinuxRISCV64.code (Discv5.ShellNow.LinuxRISCV64.pc linked) =
      nestedCode (pc initial) := congrArg Discv5.ShellNow.LinuxRISCV64.code base
  have frameEq : Discv5.ShellNow.LinuxRISCV64.timespec (Discv5.ShellNow.LinuxRISCV64.sp linked) =
      nestedFrame (sp initial) := congrArg Discv5.ShellNow.LinuxRISCV64.timespec incomingSP
  have contCode : (code (pc initial)).Contains (sitePC (pc initial) 11) :=
    offset_in_region entry.codeExtent (site_offset 11)
  have codeFit := nestedBaseNat entry
  have stackFit := frameBaseNat entry
  refine {
    ram := ?_
    image := by simpa only [base] using entry.nestedImage
    codeExtent := by simpa only [base] using entry.childExtent
    codeAlignment := by rw [base, codeFit]; have := entry.alignment; have := entry.codeRoom; omega
    stackRoom := by rw [incomingSP, stackFit]; have := entry.stackRoom; omega
    stackExtent := by simpa only [incomingSP] using entry.nestedExtent
    stackAlignment := by rw [incomingSP, stackFit]; have := entry.stackAlignment; have := entry.stackRoom; omega
    initialPC := by simpa only [base] using atPC
    registers := full
    returnAligned := by rw [returnPC]; exact site_halfword entry.alignment 11
    returnOutside := ?_
    returnExecutable := by rw [returnPC]; exact entry.boundary.execGrant _ (Or.inl contCode)
  }
  · refine {
      user := (live.1.1.registers .cur_privilege rfl).trans entry.boundary.user
      profile := fun s h => entry.boundary.profile s (nestedCPU live.1 h)
      fetchRAM := ?_
      stackRAM := ?_
      fetchContiguous := ?_
      stackContiguous := ?_
      ordinaryCode := ?_
      ordinaryStack := ?_
      separate := ?_
      distinctStack := ?_
      fetchGrant := ?_
      readGrant := ?_
      writeGrant := ?_
      unmasked := ?_
      dataProfile := fun s h => entry.boundary.dataProfile s (nestedCPU live.1 h)
    }
    · intro s stable a w width span
      have borrowedCode : Span (nestedCode (pc initial)) a w := codeEq ▸ span
      exact entry.boundary.fetch s (nestedCPU live.1 stable) a w width (Or.inr borrowedCode)
        (fun i fit => (stable.2.2 _ (span i fit)).trans (live.2 _ (Or.inr (borrowedCode i fit))))
    · intro s stable a span aligned
      exact entry.boundary.read s (nestedCPU live.1 stable) a aligned (Or.inr (frameEq ▸ span))
    · intro a w width spans
      exact entry.boundary.fetchContiguous a w width (Or.inr (codeEq ▸ spans))
    · intro a span aligned
      exact entry.boundary.dataContiguous a aligned (Or.inr (Or.inl (frameEq ▸ span)))
    · intro v inCode
      exact entry.boundary.ordinaryCode v (Or.inr (codeEq ▸ inCode))
    · intro v inStack
      exact entry.boundary.ordinaryData v (Or.inr (Or.inl (frameEq ▸ inStack)))
    · intro write text inStack inText
      exact entry.boundary.codeSeparate write text (Or.inr (Or.inl (frameEq ▸ inStack))) (Or.inr (codeEq ▸ inText))
    · intro a b sa sb diff
      exact entry.boundary.dataDistinct a b (Or.inr (Or.inl (frameEq ▸ sa))) (Or.inr (Or.inl (frameEq ▸ sb))) diff
    · intro v text
      exact entry.boundary.execGrant v (Or.inr (codeEq ▸ text))
    · intro v stack
      exact entry.boundary.readGrant v (Or.inr (frameEq ▸ stack))
    · intro v stack
      exact entry.boundary.writeGrant v (Or.inr (Or.inl (frameEq ▸ stack)))
    · intro s stable a span
      exact entry.boundary.unmasked s (nestedCPU live.1 stable) a (Or.inr (frameEq ▸ span))
  · rw [base, returnPC]
    intro outside
    have upper := outside.2
    have lower := contCode.1
    change (sitePC (pc initial) 11).toNat < (nestedBase (pc initial)).toNat + 52 at upper
    change (pc initial).toNat ≤ (sitePC (pc initial) 11).toNat at lower
    rw [codeFit] at upper
    have := entry.codeRoom
    omega

theorem run_linked_jal {p : Placement} {s initial : Machine} {rf : Registers}
    (entry : Entry p initial) (live : Cursor p initial nestedSlot rf s) :
    let before := put s .nextPC (sitePC (pc initial) 11)
    let after := put (put before .nextPC (nestedBase (pc initial))) .x1 (sitePC (pc initial) 11)
    (retireDecoded (siteAt nestedSlot).encoding.width (siteAt nestedSlot).instr).run s =
      .ok true (put after .PC (nestedBase (pc initial))) := by
  intro before after
  have next : straight (pc initial) nestedSlot = sitePC (pc initial) 11 := straight_to _ _ _ rfl
  have inStage := live.stable.trans (putStable s .nextPC (sitePC (pc initial) 11) rfl)
  have compressed := (entry.boundary.profile before inStage.1).1
  have aligned : Sail.BitVec.access (nestedBase (pc initial)) 0 = 0#1 := by
    apply halfword_aligned_of_toNat
    rw [nestedBaseNat entry]
    have := entry.alignment
    have := entry.codeRoom
    omega
  have here : before.regs.get? .PC = some (sitePC (pc initial) nestedSlot) :=
    (read_put_other _ _ _ _ (by decide)).trans live.atPC
  have step : (executeScalar (siteAt nestedSlot).scalar).run before = .ok (.Retire_Success ()) after := by
    change (execute_JAL (-84) (.Regidx 1)).run before = _
    have readNext : (get_next_pc ()).run before = .ok (sitePC (pc initial) 11) before :=
      run_read before .nextPC _ (read_put _ _ _)
    have jump := permit_jump before (nestedBase (pc initial)) aligned compressed
    simp only [execute_JAL, run_bind, readNext, run_read before .PC _ here,
      show sign_extend (m := 64) (-84 : BitVec 21) = (-84 : BitVec 21).signExtend 64 from rfl,
      nested_target, jump, GPR.run_write (put before .nextPC (nestedBase (pc initial))) .ra, run_pure]
    rfl
  have atNext : after.regs.get? .nextPC = some (nestedBase (pc initial)) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  exact retire_at (pc initial) nestedSlot _ live.atPC (by simpa only [next] using step) atNext

def linkedState (base : Address) (s : Machine) : Machine :=
  let before := put s .nextPC (sitePC base 11)
  let after := put (put before .nextPC (nestedBase base)) .x1 (sitePC base 11)
  put after .PC (nestedBase base)

structure NestedResult (p : Placement) (clock : ClockCompletion) (random : RandomReply)
    (initial s t : Machine) where
  trace : List Discv5.ShellNow.LinuxRISCV64.Observation
  traceBound : trace.length ≤ 18
  traceExact : trace = Discv5.ShellNow.LinuxRISCV64.programTrace (nestedBase (pc initial)) (frame (sp initial)).base clock
  replay : Replay p clock random (pc initial) (destination initial) (link initial) s
    (.user (observed (pc initial) nestedSlot s) :: trace.map Observation.nested) t
  grants : ∀ event ∈ trace, Granted p initial (.nested event)
  stable : Stable p (pc initial) initial t
  resume : t.regs.get? .PC = some (sitePC (pc initial) 11)
  saved : Discv5.ShellNow.LinuxRISCV64.Kept (linkedState (pc initial) s) t
  stack : t.regs.get? .x2 = some (frame (sp initial)).base
  time : t.regs.get? .x10 = some (Discv5.ShellNow.reference clock.reply)
  memory : ∀ a, ¬Discv5.ShellNow.LinuxRISCV64.Owned (nestedPlacement p) (frame (sp initial)).base a →
    t.mem[a.toNat]? = s.mem[a.toNat]?

theorem invoke_nested (callee : Equal Discv5.ShellNow.LinuxRISCV64.requirements)
    {p : Placement} {initial s : Machine} {rf : Registers} (entry : Entry p initial)
    (live : Cursor p initial nestedSlot rf s)
    (stack : rf .stack = (frame (sp initial)).base)
    (completeRegisters : ∃ regs, Discv5.ShellNow.LinuxRISCV64.agrees (linkedState (pc initial) s) regs)
    (clock : ClockCompletion) (random : RandomReply) :
    ∃ t, Nonempty (NestedResult p clock random initial s t) := by
  let base := pc initial
  let resume := sitePC base 11
  let target := nestedBase base
  let linked := linkedState base s
  have linkedPC : linked.regs.get? .PC = some target := read_put _ _ _
  have linkedRA : linked.regs.get? .x1 = some resume :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have linkedSP : linked.regs.get? .x2 = some (frame (sp initial)).base := by
    unfold linked linkedState
    rw [read_put_other _ .PC .x2 _ (by decide), read_put_other _ .x1 .x2 _ (by decide),
      read_put_other _ .nextPC .x2 _ (by decide), read_put_other _ .nextPC .x2 _ (by decide)]
    exact stack ▸ live.known .stack
  have linkedStable : Stable p (pc initial) initial linked := by
    unfold linked linkedState
    exact (((live.stable.trans (putStable s .nextPC resume rfl)).trans
      (putStable _ .nextPC target rfl)).trans (putStable _ .x1 resume rfl)).trans
      (putStable _ .PC target rfl)
  have childEntry := nested_entry entry linkedStable linkedPC linkedSP linkedRA completeRegisters
  obtain ⟨t, events, done, bounded, _, _⟩ := callee.termination (nestedPlacement p) clock linked childEntry
  have value := callee.reference (nestedPlacement p) clock linked t events childEntry done
  obtain ⟨saved, returnedStack, returnedPC⟩ :=
    callee.abi (nestedPlacement p) clock linked t events childEntry done
  obtain ⟨grants, memory⟩ :=
    callee.memorySafety (nestedPlacement p) clock linked t events childEntry done
  have linkedNativeSP : Discv5.ShellNow.LinuxRISCV64.sp linked = (frame (sp initial)).base := by
    simp [Discv5.ShellNow.LinuxRISCV64.sp, linkedSP]
  have framed (a : Address) (outside : ¬Discv5.ShellNow.LinuxRISCV64.Owned (nestedPlacement p)
      (frame (sp initial)).base a) : t.mem[a.toNat]? = s.mem[a.toNat]? :=
    memory a (by simpa only [linkedNativeSP] using outside)
  have stableChild : Stable p (pc initial) linked t := by
    refine ⟨⟨liftKept saved, ?_⟩, ?_⟩
    · intro a metadata
      apply framed
      rintro ⟨v, inside, back⟩
      exact metadata (back ▸ entry.boundary.ordinaryData v (Or.inr (Or.inl inside)))
    · intro v text
      apply framed
      rintro ⟨w, inside, back⟩
      exact entry.boundary.codeSeparate w v (Or.inr (Or.inl inside)) text back
  have ret : t.regs.get? .PC = some resume := by
    simpa [Discv5.ShellNow.LinuxRISCV64.link, linkedRA] using returnedPC
  have native := live_fetch entry nestedSlot live.stable live.atPC
  have step : Replay p clock random (pc initial) (destination initial) (link initial) s
      (.user (observed (pc initial) nestedSlot s) :: events.map Observation.nested ++ []) t :=
    .nested live.atPC (live.inside entry) native.1 native.2 (run_linked_jal entry live)
      linkedPC linkedRA done (.done _)
  have traceEq := (Discv5.ShellNow.LinuxRISCV64.exact_completed childEntry done).2
  have nativePC : Discv5.ShellNow.LinuxRISCV64.pc linked = target := by
    simp [Discv5.ShellNow.LinuxRISCV64.pc, linkedPC]
  rw [nativePC, linkedNativeSP] at traceEq
  have approved : ∀ event ∈ events, Granted p initial (.nested event) := by
    intro event member
    have actual := grants event member
    unfold Discv5.ShellNow.LinuxRISCV64.Granted at actual
    rw [nativePC, linkedNativeSP] at actual
    refine ⟨?_, ?_, ?_⟩
    · exact actual.1
    · exact actual.2.1
    · exact actual.2.2
  refine ⟨t, ⟨⟨events, bounded, traceEq, by simpa only [List.append_nil] using step, approved, linkedStable.trans stableChild,
    ret, saved, returnedStack.trans linkedSP, value, framed⟩⟩⟩

end Discv5.ShellClock.RISCV64.Linux
