import Proofs.Discv5RLPHeaderRISCV64Replay
import Proofs.Discv5MsgFinishRISCV64Calls
import Proofs.Discv5ByteEqualRISCV64Fetch

namespace Discv5.MsgFinish.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.Model.ByteEqual.RISCV64 (region_contains_offset)

set_option maxRecDepth 14000

private theorem header_trace_pc {layout : StoreBE.RISCV64.Placement} {s t : Machine} {base : Address}
    {trace : List RLPHeader.RISCV64.Access} (size : (RLPHeader.RISCV64.textRegion base).Valid)
    (run : RLPHeader.RISCV64.Retires layout base s trace t) :
    ∀ a ∈ trace, (RLPHeader.RISCV64.textRegion base).Contains a.pc := by
  induction run with
  | done => simp
  | next site member _ _ _ _ _ _ _ ih =>
    intro a seen
    rcases List.mem_cons.mp seen with rfl | other
    · obtain ⟨i, fit, eq⟩ := List.mem_iff_getElem.mp member
      have bound : ∀ j : Fin 22, (RLPHeader.RISCV64.siteAt j).offset < 68 := by decide +kernel
      have h : site.offset < 68 := eq ▸ bound ⟨i, fit⟩
      have noWrap : base.toNat + 68 ≤ 2^64 := size
      change base.toNat ≤ (base + BitVec.ofNat 64 site.offset).toNat ∧
        (base + BitVec.ofNat 64 site.offset).toNat < base.toNat + 68
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    · exact ih a other

set_option linter.unusedSimpArgs false

def headerChild (base : Address) (s : Machine) : Machine :=
  childState base 33 s (headerTarget base) (afterHeader base)

def headerRegion (s : Machine) : Region := ⟨headerAddress s, (header (length s)).length⟩

theorem header_room (s : Machine) : 25 + (header (length s)).length ≤ (output s).size := by
  change 25 + _ ≤ 24 + 1 + _ + _
  omega

theorem header_address_nat {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    (headerAddress s).toNat = (destination s).toNat + 25 := by
  have valid := entry.outputValid
  have room := header_room s
  unfold headerAddress
  rw [BitVec.toNat_add, show (25#64).toNat = 25 from rfl, Nat.mod_eq_of_lt (by omega)]

theorem header_region_valid {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) :
    (headerRegion s).base.toNat + (headerRegion s).size < 2^64 := by
  change (headerAddress s).toNat + (header (length s)).length < 2^64
  rw [header_address_nat entry]
  have valid := entry.outputValid
  have room := header_room s
  omega

theorem header_subset {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) {a : Address} (inside : (headerRegion s).Contains a) :
    (output s).Contains a := by
  have room := header_room s
  change (headerAddress s).toNat ≤ a.toNat ∧ a.toNat < (headerAddress s).toNat + (header (length s)).length at inside
  rw [header_address_nat entry] at inside
  change (destination s).toNat ≤ a.toNat ∧ a.toNat < (destination s).toNat + (output s).size
  omega

theorem header_registers {p : Placement} {s t : Machine} {base : Address} (ready : HeaderReady p s t base) :
    let child := headerChild base t
    child.regs.get? .x10 = some (headerAddress s) ∧
      child.regs.get? .x11 = some (length s) ∧ child.regs.get? .x12 = some 192#64 := by
  simp (config := {decide := true}) only [headerChild, childState, prepared, read_put_other,
    ready.dst, ready.len, ready.tag, and_self]

theorem header_bytes {p : Placement} {s t : Machine} {base : Address} (ready : HeaderReady p s t base) :
    let child := headerChild base t
    RLPHeader.ethlibReference (RLPHeader.RISCV64.inputValue child) (RLPHeader.RISCV64.tag child) =
      header (length s) := by
  obtain ⟨_, ln, tg⟩ := header_registers ready
  change RLPHeader.ethlibReference ((headerChild base t).regs.get? .x11 |>.getD 0)
    ((headerChild base t).regs.get? .x12 |>.getD 0) = _
  rw [ln, tg]
  rfl

theorem header_out {p : Placement} {s t : Machine} {base : Address} (ready : HeaderReady p s t base) :
    RLPHeader.RISCV64.output (headerChild base t) = headerRegion s := by
  obtain ⟨dest, len, tag⟩ := header_registers ready
  unfold RLPHeader.RISCV64.output RLPHeader.RISCV64.result headerRegion
  change Region.mk (((headerChild base t).regs.get? .x10).getD 0)
    (RLPHeader.reference (((headerChild base t).regs.get? .x11).getD 0) (((headerChild base t).regs.get? .x12).getD 0)).length = _
  rw [dest, len, tag]
  simp only [Option.getD_some]
  have h := RLPHeader.ethlibReference_eq (length s) 0xc0#64 (.inr rfl)
  rw [← h]
  rfl

theorem from_header_kept {s t : Machine} (kept : RLPHeader.RISCV64.Kept s t) : Kept s t := by
  refine ⟨?_, kept.tags, kept.effects, kept.counter, kept.choice⟩
  intro r fixed
  apply kept.protectedRegisters
  cases r <;> simp_all only [volatile, RLPHeader.RISCV64.WritableRegister, Bool.true_eq_false]

theorem mapped_bytes_agree (a b : LinuxMapping) (same : a.byteAt = b.byteAt) (addr : Address) (n : Nat) :
    mappedBytes a addr n = mappedBytes b addr n := by
  induction n generalizing addr with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => exact congrFun same addr
    | succ i => simp only [mappedBytes, same, ih]

theorem read_at_view {a b : LinuxMapping} {s : Machine} {virtual physical : Address} {width : Nat}
    {access : MemoryAccessType mem_payload} (same : a.byteAt = b.byteAt)
    (ram : ReadAt a s virtual physical width access) : ReadAt b s virtual physical width access := by
  refine ⟨ram.1, ?_⟩
  have read := ram.2
  rwa [mapped_bytes_agree a b same] at read

theorem header_entry {p : Placement} {s t : Machine} {base : Address}
    (entry : Entry p s base) (ready : HeaderReady p s t base) :
    RLPHeader.RISCV64.Entry (headerLayout p) (headerChild base t) (headerTarget base) := by
  let child := headerChild base t
  have frame : Frame p s child := child_frame ready.cursor
  have stack : child.regs.get? .x2 = some (RISCV64.stack s).base := by
    simp (config := {decide := true}) only [child, headerChild, childState, prepared, read_put_other, ready.cursor.stack]
  have atLink : child.regs.get? .x1 = some (afterHeader base) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have ret : RLPHeader.RISCV64.link child = afterHeader base := by
    change (child.regs.get? .x1).getD 0 = _
    rw [atLink]
    rfl
  have retHit : (callerCode base).Contains (afterHeader base) := caller_contains entry 94 (by decide)
  have retNat : (afterHeader base).toNat = base.toNat + 94 := offset_nat entry 94 (by decide)
  obtain ⟨d, l, tag⟩ := header_registers ready
  have headOut := header_out ready
  refine {
    pc := read_put _ _ _
    codeAligned := header_align entry
    codeExtent := entry.headerValid
    outputExtent := headOut.symm ▸ Nat.le_of_lt (header_region_valid entry)
    pointerNoWrap := headOut.symm ▸ header_region_valid entry
    loaded := ?_
    validTag := ?_
    pointerValue := ?_
    lengthValue := ?_
    tagValue := ?_
    stack := ⟨_, stack, child_stack_aligned entry⟩
    linkValue := ret.symm ▸ atLink
    linkAligned := by rw [ret, retNat]; have := entry.alignment; omega
    linkOutside := fun hit => entry.headerCallerApart _ hit (ret.symm ▸ retHit)
    linkExecutable := ret.symm ▸ entry.platform.execGrant _ (.inl retHit)
    platform := ?_ }
  · intro i live
    have inside := region_contains_offset (headerCode base) entry.headerValid i (by
      change i < 66 at live
      change i < 68
      omega)
    exact (code_unchanged entry frame (.inr (.inl inside))).trans (entry.headerLoaded i live)
  · change RLPHeader.ValidBase ((child.regs.get? .x12).getD 0)
    rw [tag]
    exact .inr rfl
  · change child.regs.get? .x10 = some ((child.regs.get? .x10).getD 0)
    rw [d]
    rfl
  · change child.regs.get? .x11 = some ((child.regs.get? .x11).getD 0)
    rw [l]
    rfl
  · change child.regs.get? .x12 = some ((child.regs.get? .x12).getD 0)
    rw [tag]
    rfl
  · rw [headOut]
    have stable (u : Machine) (kept : RLPHeader.RISCV64.Kept child u) (ram : RAMFrame p.ordinary child u) :
        Stable p s u := ⟨frame.stable.1.trans (from_header_kept kept), frame.stable.2.trans ram⟩
    exact {
      user := (frame.stable.1.registers .cur_privilege rfl).trans entry.platform.user
      profile := fun u kept => entry.platform.profile u (frame.stable.1.trans (from_header_kept kept))
      fetchRAM := fun u kept ram a w width span =>
        read_at_view (a := view p u) (b := StoreBE.RISCV64.codeView (headerLayout p) u) rfl
          (entry.platform.fetchRam u (stable u kept ram) a w width (.inr (.inl span)))
      storeRAM := fun u kept ram a granted => entry.platform.outputRam u (stable u kept ram) a (header_subset entry granted)
      execGrant := fun a hit => entry.platform.execGrant a (.inr (.inl hit))
      writeGrant := fun a hit => entry.platform.outputGrant a (header_subset entry hit)
      codeOrdinary := fun a hit => entry.platform.codeOrdinary a (.inr (.inl hit))
      outputOrdinary := fun a hit => entry.platform.outputOrdinary a (header_subset entry hit)
      disjoint := fun a b hit dst => entry.platform.separateOutput a b (.inl (.inr (.inl hit))) (header_subset entry dst)
      distinct := fun a b left right => entry.platform.outputDistinct a b (header_subset entry left) (header_subset entry right) }

theorem inline_header {p : Placement} {s u t : Machine} {base : Address} {trace : List RLPHeader.RISCV64.Access}
    (entry : Entry p s base)
    (run : RLPHeader.RISCV64.Retires (headerLayout p) (headerTarget base) u trace t)
    (inside : ∀ ev ∈ trace, (headerCode base).Contains ev.pc) :
    Replay base (link s) u (trace.map headerAccess) t := by
  induction run with
  | done => exact .done _
  | next site member pc fetched decoded retired _ _ _ ih =>
    refine .header site member pc (fun eq => entry.linkApart.1 (.inr (.inl ?_))) fetched decoded retired
      (ih (fun e h => inside e (List.mem_cons_of_mem _ h)))
    have atPc := inside _ List.mem_cons_self
    exact eq ▸ atPc

def afterHeaderMemory (p : Placement) (s : Machine) : Machine :=
  StoreBE.RISCV64.outputMemory (headerLayout p) (initialized p s) (headerAddress s) (header (length s))

structure HeaderDone (p : Placement) (s t : Machine) (base : Address) : Prop where
  cursor : Cursor p s base 34 t
  dst : t.regs.get? .x10 = some (headerAddress s + BitVec.ofNat 64 (header (length s)).length)
  scratchReg : t.regs.get? .x26 = some (scratch s)
  lengthReg : t.regs.get? .x18 = some (length s)
  messageReg : t.regs.get? .x19 = some (destination s)
  contents : t.mem = (afterHeaderMemory p s).mem

theorem header_memory_congr (p : Placement) {a b : Machine} (address : Address) (bytes : List (BitVec 8))
    (same : a.mem = b.mem) :
    (StoreBE.RISCV64.outputMemory (headerLayout p) a address bytes).mem =
      (StoreBE.RISCV64.outputMemory (headerLayout p) b address bytes).mem := by
  induction bytes generalizing a b address with
  | nil => exact same
  | cons byte rest ih =>
    apply ih
    change a.mem.insert _ _ = b.mem.insert _ _
    rw [same]

theorem call_header {p : Placement} {s u : Machine} {base : Address} (callee : CheckedHeader)
    (entry : Entry p s base) (ready : HeaderReady p s u base) :
    ∃ t trace, RLPHeader.RISCV64.Entry (headerLayout p) (headerChild base u) (headerTarget base) ∧
      RLPHeader.RISCV64.Completed (headerLayout p) (headerTarget base) (headerChild base u) t trace ∧
      Replay base (link s) u (event base 33 :: trace.map headerAccess) t ∧ HeaderDone p s t base ∧ trace.length ≤ 74 := by
  let child := headerChild base u
  have start := header_entry entry ready
  have frame : Frame p s child := child_frame ready.cursor
  obtain ⟨t, trace, done, count, unique⟩ := callee.termination (headerLayout p) child (headerTarget base) start
  have safe := callee.memorySafety (headerLayout p) child (headerTarget base) t trace start done
  have abi := callee.abi (headerLayout p) child (headerTarget base) t trace start done
  have cert := callee.reference (headerLayout p) child (headerTarget base) t trace start done
  obtain ⟨d, _, _⟩ := header_registers ready
  have dst : RLPHeader.RISCV64.pointer child = headerAddress s := by
    change (child.regs.get? .x10).getD 0 = _
    rw [d]
    rfl
  have stack : child.regs.get? .x2 = some (RISCV64.stack s).base := by
    simp (config := {decide := true}) only [child, headerChild, childState, prepared, read_put_other, ready.cursor.stack]
  have lr : child.regs.get? .x1 = some (afterHeader base) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have ret : RLPHeader.RISCV64.link child = afterHeader base := by
    change (child.regs.get? .x1).getD 0 = _
    rw [lr]
    rfl
  have outputRoute (i : Nat) (hi : i < (RLPHeader.RISCV64.output child).size) :
      (output s).Contains (RLPHeader.RISCV64.pointer child + BitVec.ofNat 64 i) := by
    apply header_subset entry
    change (headerRegion s).Contains _
    rw [dst]
    have bound : (headerRegion s).Valid := Nat.le_of_lt (header_region_valid entry)
    exact region_contains_offset _ bound i (by rwa [header_out ready] at hi)
  obtain ⟨last, path, returnedSlot, _⟩ := RLPHeader.RISCV64.Scheduled.uniform_replay start
  have same : last = t := (unique _ _ ⟨path.serial, returnedSlot, fun ev seen eq =>
    start.linkOutside (eq ▸ header_trace_pc start.codeExtent path.serial ev seen)⟩).1
  have slots := same ▸ path.slots
  have after : Frame p s t := by
    refine ⟨⟨frame.stable.1.trans (from_header_kept abi.2.2.2), frame.stable.2.trans safe.2.2⟩, ?_,
      Discv5.RISCV64.RegistersPresent.trans frame.slots slots⟩
    intro phys outside
    refine (safe.2.1 phys.toNat (fun ⟨i, hi, eq⟩ => outside
      ⟨_, .inr (outputRoute i hi), BitVec.eq_of_toNat_eq eq⟩)).trans (frame.outside _ outside)
  have keepStack : StackCells p s t := by
    intro a here
    refine (safe.2.1 _ (fun ⟨i, hi, eq⟩ => ?_)).trans (ready.cursor.memory a here)
    exact entry.platform.disjoint _ _ (.inr (.inr (outputRoute i hi))) here (BitVec.eq_of_toNat_eq eq).symm
  have result := cert
  dsimp only at result
  rw [header_bytes ready, dst] at result
  have preserved (reg : Register) (h : RLPHeader.RISCV64.WritableRegister reg = false) :
      t.regs.get? reg = child.regs.get? reg := abi.2.2.2.protectedRegisters reg h
  have scratchKeep : child.regs.get? .x26 = some (scratch s) := by
    simp (config := {decide := true}) only [child, headerChild, childState, prepared, read_put_other, ready.scratchReg]
  have lengthKeep : child.regs.get? .x18 = some (length s) := by
    simp (config := {decide := true}) only [child, headerChild, childState, prepared, read_put_other, ready.lengthReg]
  have messageKeep : child.regs.get? .x19 = some (destination s) := by
    simp (config := {decide := true}) only [child, headerChild, childState, prepared, read_put_other, ready.messageReg]
  have contents := result.1.trans (header_memory_congr p _ _ ready.contents)
  have path := (header_branch entry ready).raw.append
    (inline_header entry done.1 (fun ev h => (safe.1 ev h).1))
  exact ⟨t, trace, start, done, path, ⟨⟨after, abi.1.trans (congrArg some ret), abi.2.1.trans stack, keepStack⟩,
    result.2, (preserved .x26 rfl).trans scratchKeep, (preserved .x18 rfl).trans lengthKeep,
    (preserved .x19 rfl).trans messageKeep, contents⟩, count⟩

end Discv5.MsgFinish.RISCV64
