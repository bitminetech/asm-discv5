import Proofs.Discv5MsgFinishRISCV64Header

namespace Discv5.MsgFinish.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.Model.ByteEqual.RISCV64 (region_contains_offset)

set_option maxRecDepth 14000
set_option linter.unusedSimpArgs false

def payloadAddress (s : Machine) : Address := headerAddress s + BitVec.ofNat 64 (header (length s)).length
def payloadRegion (s : Machine) : Region := ⟨payloadAddress s, (length s).toNat⟩

theorem payload_offset (s : Machine) :
    payloadAddress s = destination s + BitVec.ofNat 64 (25 + (header (length s)).length) := by
  unfold payloadAddress headerAddress
  rw [BitVec.add_assoc, show 25#64 = BitVec.ofNat 64 25 from rfl, ← BitVec.ofNat_add]

theorem payload_room (s : Machine) :
    25 + (header (length s)).length + (length s).toNat ≤ (output s).size := by
  change 25 + _ + _ ≤ 24 + 1 + _ + _
  omega

theorem payload_address_nat {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    (payloadAddress s).toNat = (destination s).toNat + (25 + (header (length s)).length) := by
  have fit := payload_room s
  have valid := entry.outputValid
  rw [payload_offset, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem payload_region_valid {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) : (payloadRegion s).Valid := by
  change (payloadAddress s).toNat + (length s).toNat ≤ 2^64
  rw [payload_address_nat entry]
  have valid := entry.outputValid
  have room := payload_room s
  omega

theorem payload_subset {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) {a : Address} (inside : (payloadRegion s).Contains a) :
    (output s).Contains a := by
  have room := payload_room s
  change (payloadAddress s).toNat ≤ a.toNat ∧ a.toNat < (payloadAddress s).toNat + (length s).toNat at inside
  rw [payload_address_nat entry] at inside
  change (destination s).toNat ≤ a.toNat ∧ a.toNat < (destination s).toNat + (output s).size
  omega

structure CopyReady (p : Placement) (s t : Machine) (base : Address) : Prop where
  cursor : Cursor p s base 38 t
  dst : t.regs.get? .x10 = some (payloadAddress s)
  src : t.regs.get? .x11 = some (source s)
  count : t.regs.get? .x12 = some (length s)
  messageReg : t.regs.get? .x19 = some (destination s)
  contents : t.mem = (afterHeaderMemory p s).mem

theorem prepare_copy {p : Placement} {s u : Machine} {base : Address} (entry : Entry p s base)
    (before : HeaderDone p s u base) :
    ∃ t, BodyReplay base (link s) u [event base 34, event base 35, event base 36, event base 37] t ∧
      CopyReady p s t base := by
  obtain ⟨h34, c35⟩ := before.cursor.upperAt (j := 35) entry .x17 3 rfl rfl
  let t35 := writeAdvance base 34 u .x17 0x3000 (sitePC base 35)
  have c35' : Cursor p s base 35 t35 := c35
  have offset35 : Gpr.read (prepared base 35 t35) .x17 = some 0x3000 := by
    simp (config := {decide := true}) only [t35, prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put]
  obtain ⟨h35, c36⟩ := c35'.addAt (j := 36) entry .x17 .x17 0x3000 (-1272) offset35 rfl rfl
  let t36 := writeAdvance base 35 t35 .x17 0x2b08 (sitePC base 36)
  have c36' : Cursor p s base 36 t36 := c36
  have offset36 : Gpr.read (prepared base 36 t36) .x17 = some 0x2b08 := by
    simp (config := {decide := true}) only [t36, prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put]
  have scratch36 : Gpr.read (prepared base 36 t36) .x26 = some (scratch s) := by
    simp (config := {decide := true}) only [t36, t35, prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, before.scratchReg]
  obtain ⟨h36, c37⟩ := c36'.sumAt (j := 37) entry .x11 .x26 .x17 (scratch s) 0x2b08 scratch36 offset36 rfl rfl
  let t37 := writeAdvance base 36 t36 .x11 (source s) (sitePC base 37)
  have c37' : Cursor p s base 37 t37 := c37
  have length37 : Gpr.read (prepared base 37 t37) .x18 = some (length s) := by
    simp (config := {decide := true}) only [t37, t36, t35, prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, before.lengthReg]
  obtain ⟨h37, c38⟩ := c37'.sumAt (j := 38) entry .x12 .zero .x18 0 (length s) rfl length37 rfl rfl
  let t38 := writeAdvance base 37 t37 .x12 (0#64 + length s) (sitePC base 38)
  refine ⟨t38, h34.append (h35.append (h36.append h37)), c38, ?_, ?_, ?_, ?_, before.contents⟩
  all_goals simp (config := {decide := true}) only [t38, t37, t36, t35, prepared, writeAdvance, Gpr.write,
    read_put_other, read_put, before.dst, before.messageReg, BitVec.zero_add, payloadAddress]

def copyChild (base : Address) (s : Machine) : Machine :=
  childState base 38 s (copyTarget base) (afterCopy base)

theorem from_copy_kept {s t : Machine} (kept : Copy.RISCV64.Kept s t) : Kept s t := by
  refine ⟨?_, kept.tags, kept.effects, kept.counter, kept.choice⟩
  intro r fixed
  apply kept.protectedRegisters
  cases r <;> simp_all only [volatile, Copy.RISCV64.WritableRegister, Bool.true_eq_false]

theorem copy_regs {p : Placement} {s u : Machine} {base : Address} (ready : CopyReady p s u base) :
    let child := copyChild base u
    child.regs.get? .x10 = some (payloadAddress s) ∧ child.regs.get? .x11 = some (source s) ∧
      child.regs.get? .x12 = some (length s) ∧ child.regs.get? .x1 = some (afterCopy base) := by
  simp (config := {decide := true}) only [copyChild, childState, prepared, read_put_other, read_put,
    ready.dst, ready.src, ready.count, and_self]

theorem copy_entry {p : Placement} {s u : Machine} {base : Address} (entry : Entry p s base)
    (ready : CopyReady p s u base) : Copy.RISCV64.Entry (layout p) (copyTarget base) (copyChild base u) := by
  let child := copyChild base u
  have frame : Frame p s child := child_frame ready.cursor
  obtain ⟨dst, src, len, ret⟩ := copy_regs ready
  have outputEq : Copy.RISCV64.output child = payloadRegion s := by
    change Region.mk (child.regs.get? .x10 |>.getD 0) (child.regs.get? .x12 |>.getD 0).toNat = _
    rw [dst, len]
    rfl
  have inputEq : Copy.RISCV64.input child = input s := by
    change Region.mk (child.regs.get? .x11 |>.getD 0) (child.regs.get? .x12 |>.getD 0).toNat = _
    rw [src, len]
    rfl
  have returnEq : Copy.RISCV64.link child = afterCopy base := by
    change (child.regs.get? .x1).getD 0 = _
    rw [ret]
    rfl
  have retHit : (callerCode base).Contains (afterCopy base) := caller_contains entry 110 (by decide)
  have retNat : (afterCopy base).toNat = base.toNat + 110 := offset_nat entry 110 (by decide)
  have stack : child.regs.get? .x2 = some (RISCV64.stack s).base := by
    simp (config := {decide := true}) only [child, copyChild, childState, prepared, read_put_other, ready.cursor.stack]
  refine {
    loaded := ?_, atEntry := read_put _ _ _
    outputRegister := by change child.regs.get? .x10 = some ((child.regs.get? .x10).getD 0); rw [dst]; rfl
    sourceRegister := by change child.regs.get? .x11 = some ((child.regs.get? .x11).getD 0); rw [src]; rfl
    lengthRegister := by change child.regs.get? .x12 = some ((child.regs.get? .x12).getD 0); rw [len]; rfl
    linkRegister := returnEq.symm ▸ ret
    imageFit := entry.copyValid
    inputFit := inputEq.symm ▸ entry.sourceValid
    bufferDisjoint := ?_
    outputFit := outputEq.symm ▸ payload_region_valid entry
    virtualDisjoint := ?_
    codeAligned := copy_align entry
    stack := ⟨_, stack, child_stack_aligned entry⟩
    linkAligned := halfword_aligned_of_toNat _ (by rw [returnEq, retNat]; have := entry.alignment; omega)
    linkExecutable := returnEq.symm ▸ entry.platform.execGrant _ (.inl retHit)
    returnOutside := fun hit => entry.copyCallerApart _ hit (returnEq.symm ▸ retHit)
    ram := ?_ }
  · intro i
    have inside := region_contains_offset (copyCode base) entry.copyValid i.val (by exact i.isLt)
    exact (code_unchanged entry frame (.inr (.inr inside))).trans (entry.copyLoaded i)
  · rw [inputEq, outputEq]
    exact fun a i o => entry.sourceOutputApart a i (payload_subset entry o)
  · rw [outputEq]
    exact fun _ code out => entry.outputTextApart _ (payload_subset entry out) (.inr (.inr code))
  · rw [inputEq, outputEq]
    have stable (t : Machine) (kept : Copy.RISCV64.Kept child t) (ram : RAMFrame p.ordinary child t) :
        Stable p s t := ⟨frame.stable.1.trans (from_copy_kept kept), frame.stable.2.trans ram⟩
    exact {
      user := (frame.stable.1.registers .cur_privilege rfl).trans entry.platform.user
      profile := fun t k => entry.platform.profile t (frame.stable.1.trans (from_copy_kept k))
      fetchRAM := fun t k r a w width span _ =>
        read_at_view (a := view p t) (b := Copy.RISCV64.codeView (layout p) t) rfl
          (entry.platform.fetchRam t (stable t k r) a w width (.inr (.inr span)))
      inputRAM := fun t k r a span =>
        read_at_view (a := view p t) (b := Copy.RISCV64.codeView (layout p) t) rfl
          (entry.platform.bytesRam t (stable t k r) a span)
      addressUnmasked := fun t k r a span => entry.platform.readAddress t (stable t k r) a (.inl span)
      dataProfile := fun t k r => entry.platform.dataProfile t (stable t k r)
      readGrant := fun a hit => entry.platform.readGrant a (.inl hit)
      storeRAM := fun t k r a hit => entry.platform.outputRam t (stable t k r) a (payload_subset entry hit)
      execGrant := fun a hit => entry.platform.execGrant a (.inr (.inr hit))
      writeGrant := fun a hit => entry.platform.outputGrant a (payload_subset entry hit)
      codeOrdinary := fun a hit => entry.platform.codeOrdinary a (.inr (.inr hit))
      inputOrdinary := entry.platform.inputOrdinary
      outputOrdinary := fun a hit => entry.platform.outputOrdinary a (payload_subset entry hit)
      disjoint := fun a b code out => entry.platform.separateOutput a b (.inl (.inr (.inr code))) (payload_subset entry out)
      buffersDisjoint := fun a b src out => entry.platform.separateOutput a b (.inr src) (payload_subset entry out)
      distinct := fun a b left right => entry.platform.outputDistinct a b (payload_subset entry left) (payload_subset entry right) }

theorem inline_copy {p : Placement} {s u t : Machine} {base : Address} {trace : List Copy.RISCV64.Access}
    (entry : Entry p s base) (run : Copy.RISCV64.Retires (copyTarget base) u trace t) :
    Replay base (link s) u (trace.map copyAccess) t := by
  induction run with
  | done => exact .done _
  | next site member pc fetched decoded retired _ _ ih =>
    exact .copy site member pc (fun eq => entry.linkApart.1 (.inr (.inr (eq ▸
      region_contains_offset (copyCode base) entry.copyValid site.offset (Copy.RISCV64.siteBound member)))))
      fetched decoded retired ih

theorem input_bytes_agree (p : Placement) {s t : Machine} (addr : Address) (n : Nat)
    (same : ∀ i < n, s.mem[(p.physical (addr + BitVec.ofNat 64 i)).toNat]? = t.mem[(p.physical (addr + BitVec.ofNat 64 i)).toNat]?) :
    Copy.RISCV64.inputBytes (layout p) s n addr = Copy.RISCV64.inputBytes (layout p) t n addr := by
  induction n generalizing addr with
  | zero => rfl
  | succ n ih =>
    unfold Copy.RISCV64.inputBytes
    congr 1
    · have outer := same 0 (by omega)
      simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at outer
      exact congrArg (fun o : Option (BitVec 8) => o.getD 0) outer
    · apply ih
      intro i hi
      rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      exact same _ (by omega)

theorem copy_memory_congr (p : Placement) {a b : Machine} (addr : Address) (bytes : List (BitVec 8))
    (same : a.mem = b.mem) :
    (Copy.RISCV64.outputMemory (layout p) a addr bytes).mem =
      (Copy.RISCV64.outputMemory (layout p) b addr bytes).mem := by
  induction bytes generalizing a b addr with
  | nil => exact same
  | cons byte tail ih =>
    apply ih
    change a.mem.insert _ _ = b.mem.insert _ _
    rw [same]

def afterCopyMemory (p : Placement) (s : Machine) : Machine :=
  Copy.RISCV64.outputMemory (layout p) (afterHeaderMemory p s) (payloadAddress s) (payload p s)

structure CopyDone (p : Placement) (s t : Machine) (base : Address) : Prop where
  cursor : Cursor p s base 39 t
  dst : t.regs.get? .x10 = some (payloadAddress s + length s)
  messageReg : t.regs.get? .x19 = some (destination s)
  contents : t.mem = (afterCopyMemory p s).mem

def canonicalCopyTrace (base : Address) (s : Machine) : List Copy.RISCV64.Access :=
  Copy.RISCV64.publicTrace (copyTarget base) (length s).toNat (payloadAddress s) (source s)

theorem call_copy {p : Placement} {s u : Machine} {base : Address} (callee : CheckedCopy)
    (entry : Entry p s base) (ready : CopyReady p s u base) :
    ∃ t, Copy.RISCV64.Entry (layout p) (copyTarget base) (copyChild base u) ∧
      Copy.RISCV64.Call (copyTarget base) (copyChild base u) t (canonicalCopyTrace base s) ∧
      Replay base (link s) u (event base 38 :: (canonicalCopyTrace base s).map copyAccess) t ∧
      CopyDone p s t base := by
  let child := copyChild base u
  have start := copy_entry entry ready
  have frame : Frame p s child := child_frame ready.cursor
  obtain ⟨dst, src, len, ret⟩ := copy_regs ready
  have dstVal : Copy.RISCV64.pointer child = payloadAddress s := by
    change (child.regs.get? .x10).getD 0 = _
    rw [dst]
    rfl
  have lenVal : Copy.RISCV64.count child = length s := by
    change (child.regs.get? .x12).getD 0 = _
    rw [len]
    rfl
  have linkVal : Copy.RISCV64.link child = afterCopy base := by
    change (child.regs.get? .x1).getD 0 = _
    rw [ret]
    rfl
  have inputEq : Copy.RISCV64.input child = input s := by
    unfold Copy.RISCV64.input input
    change Region.mk ((child.regs.get? .x11).getD 0) (Copy.RISCV64.count child).toNat = _
    rw [src, lenVal]
    rfl
  have outputEq : Copy.RISCV64.output child = payloadRegion s := by
    unfold Copy.RISCV64.output payloadRegion
    rw [dstVal, lenVal]
  have countReg : child.regs.get? .x12 = some (BitVec.ofNat 64 (length s).toNat) := by
    rwa [BitVec.ofNat_toNat]
  let final := (Copy.RISCV64.loopPlan (layout p) (copyTarget base) (afterCopy base) (length s).toNat
    child (payloadAddress s) (source s)).2
  have countAlign : Sail.BitVec.access (afterCopy base) 0 = 0#1 := linkVal ▸ start.linkAligned
  have witness := Copy.RISCV64.loop_fetched start.ram (Copy.RISCV64.Kept.refl child) (RAMFrame.refl _ _) start.loaded
    start.codeAligned start.imageFit start.atEntry dst src ret countAlign (length s).toNat (length s).isLt countReg
    (fun i hi => outputEq.symm ▸ region_contains_offset (payloadRegion s) (payload_region_valid entry) i hi)
    (fun i hi => inputEq.symm ▸ region_contains_offset (input s) entry.sourceValid i hi)
  obtain ⟨run, _, returned, memory, _, _⟩ := witness
  have done : Copy.RISCV64.Call (copyTarget base) child final (canonicalCopyTrace base s) := by
    refine ⟨run.forget, linkVal.symm ▸ returned, ?_⟩
    intro e seen eq
    obtain ⟨i, bounded, atPc⟩ := Copy.RISCV64.trace_pcs seen
    exact start.returnOutside (eq ▸ atPc.symm ▸ region_contains_offset (copyCode base) entry.copyValid i bounded)
  have safe := callee.memorySafety (layout p) (copyTarget base) child final _ start done
  have abi := callee.abi (layout p) (copyTarget base) child final _ start done
  have cert := callee.reference (layout p) (copyTarget base) child final _ start done
  have written (i : Nat) (hi : i < (Copy.RISCV64.output child).size) :
      (output s).Contains (Copy.RISCV64.pointer child + BitVec.ofNat 64 i) := by
    rw [outputEq] at hi
    rw [dstVal]
    exact payload_subset entry (region_contains_offset (payloadRegion s) (payload_region_valid entry) i hi)
  have after : Frame p s final := by
    refine ⟨⟨frame.stable.1.trans (from_copy_kept abi.1), frame.stable.2.trans safe.2.2.2.2⟩, ?_,
      frame.slots.trans (.copy start done)⟩
    intro phys outside
    refine (safe.2.2.2.1 _ (fun ⟨i, hi, eq⟩ => outside
      ⟨_, .inr (written i hi), BitVec.eq_of_toNat_eq eq⟩)).trans (frame.outside _ outside)
  have stackCells : StackCells p s final := by
    intro a here
    refine (safe.2.2.2.1 _ (fun ⟨i, hi, eq⟩ => ?_)).trans (ready.cursor.memory a here)
    exact entry.platform.disjoint _ _ (.inr (.inr (written i hi))) here (BitVec.eq_of_toNat_eq eq).symm
  have sourceSame : Copy.RISCV64.inputBytes (layout p) child (length s).toNat (source s) = payload p s := by
    apply input_bytes_agree
    intro i hi
    have point := region_contains_offset (input s) entry.sourceValid i hi
    refine frame.outside _ (fun ⟨loan, granted, eq⟩ => ?_)
    rcases granted with stk | out
    · exact entry.platform.disjoint _ _ (.inr (.inl point)) stk eq
    · exact entry.platform.separateOutput _ _ (.inr point) out eq
  have contents : final.mem = (afterCopyMemory p s).mem := by
    change final.mem = (Copy.RISCV64.outputMemory (layout p) (afterHeaderMemory p s) (payloadAddress s) (payload p s)).mem
    rw [memory, sourceSame]
    exact copy_memory_congr p _ _ ready.contents
  have result := cert.2
  rw [dstVal, lenVal] at result
  have stk : child.regs.get? .x2 = some (stack s).base := by
    simp (config := {decide := true}) only [child, copyChild, childState, prepared, read_put_other, ready.cursor.stack]
  have message : child.regs.get? .x19 = some (destination s) := by
    simp (config := {decide := true}) only [child, copyChild, childState, prepared, read_put_other, ready.messageReg]
  exact ⟨final, start, done, (copy_branch entry ready.cursor).raw.append (inline_copy entry done.retires),
    ⟨⟨after, returned, abi.2.1.trans stk, stackCells⟩, result,
      (abi.1.protectedRegisters .x19 rfl).trans message, contents⟩⟩

end Discv5.MsgFinish.RISCV64
