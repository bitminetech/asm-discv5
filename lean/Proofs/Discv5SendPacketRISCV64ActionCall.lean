import Proofs.Discv5SendPacketRISCV64ActionMemory
import Equal.Discv5ZeroRISCV64

namespace Discv5.SendPacket.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view stackPointer savedGpr saved_values_equal)

set_option Elab.async false
set_option maxRecDepth 4096

private theorem lift_action_kept {s t : Machine} (kept : Discv5.Action.RISCV64.Kept s t) : Kept s t := by
  refine ⟨?_, kept.tags, kept.effects, kept.cycles, kept.choices⟩
  intro r untouched
  exact kept.registers r (Bool.or_eq_false_iff.mp untouched).1

private theorem lift_action_text {base a : Address}
    (text : Discv5.Action.RISCV64.TextLoan (actionPC base) a) : TextLoan base a := .inr (.inl text)

theorem action_writes {p : Placement} {s : Machine} {base a : Address}
    (ready : ActionReady p s base (actionStart p s base)) (values : ActionMemory p s base)
    (write : Discv5.Action.RISCV64.CanWrite p (actionStart p s base) a) : CanWrite p s a := by
  rcases write with localWrite | bufferWrite
  · rw [action_stack ready] at localWrite
    exact .inl (.inr localWrite)
  · unfold Discv5.Action.RISCV64.bufferLoan at bufferWrite
    rw [values.buffer, values.capacity] at bufferWrite
    exact .inr bufferWrite

private theorem action_scratch_read {p : Placement} {s : Machine} {base a : Address}
    (values : ActionMemory p s base)
    (read : (Discv5.Action.RISCV64.scratchLoan (actionStart p s base)).Contains a) : ReadOnly p s a := by
  left
  simpa only [Discv5.Action.RISCV64.scratchLoan, Discv5.Action.RISCV64.scratchField, values.scratch] using read

theorem action_reads {p : Placement} {s : Machine} {base a : Address}
    (ready : ActionReady p s base (actionStart p s base)) (values : ActionMemory p s base)
    (read : Discv5.Action.RISCV64.CanRead p (actionStart p s base) a) : CanRead p s a :=
  read.elim (fun h => .inl (action_scratch_read values h)) (fun h => .inr (action_writes ready values h))

private theorem action_user {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (ready : ActionReady p s base (actionStart p s base)) :
    (actionStart p s base).regs.get? .cur_privilege = some .User :=
  (ready.frame.stable.1.registers _ (by decide)).trans entry.platform.user

theorem action_boundary {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (ready : ActionReady p s base (actionStart p s base))
    (values : ActionMemory p s base) : Discv5.Action.RISCV64.Boundary p (actionStart p s base) (actionPC base) := by
  have kept (t : Machine) (h : Discv5.Action.RISCV64.Kept (actionStart p s base) t) : Kept s t :=
    ready.frame.stable.1.trans (lift_action_kept h)
  have stable (t : Machine) (h : Discv5.Action.RISCV64.Stable p (actionStart p s base) t) : Stable p s t :=
    ⟨kept t h.1, ready.frame.stable.2.trans h.2⟩
  refine { user := action_user entry ready
           profile := fun t h => entry.platform.profile t (kept t h)
           fetch := ?_
           readWord := fun t h a grant => entry.platform.readWord t (stable t h) a
             (fun i hi => action_reads ready values (grant i hi))
           writeWord := fun t h a grant => entry.platform.writeWord t (stable t h) a
             (fun i hi => action_writes ready values (grant i hi))
           writeByte := fun t h a grant => entry.platform.writeByte t (stable t h) a
             (action_writes ready values (.inr grant))
           readAddress := fun t h a grant => entry.platform.readAddress t (stable t h) a
             (action_reads ready values grant)
           dataProfile := fun t h => entry.platform.dataProfile t (stable t h)
           execGrant := fun a grant => entry.platform.executable a (lift_action_text grant)
           readGrant := fun a grant => entry.platform.readable a (action_reads ready values grant)
           writeGrant := fun a grant => entry.platform.writable a (action_writes ready values grant)
           normal := fun a grant => entry.platform.normal a (action_writes ready values grant)
           contiguous := fun a grant => entry.platform.contiguous a (fun i hi => action_writes ready values (grant i hi))
           readBlind := ?_
           writeDistinct := fun a b ha hb => entry.platform.writeDistinct a b
             (action_writes ready values ha) (action_writes ready values hb) }
  · intro t h a n size ranges
    exact entry.platform.fetch t (stable t h) a n size (fun i hi => lift_action_text
      (ranges.elim (fun caller => .inl (caller i hi)) (fun child => .inr (child i hi))))
  · intro a b read write
    exact entry.platform.readBlind a b
      (read.elim (fun text => .inl (lift_action_text text)) (fun scratch => .inr (action_scratch_read values scratch)))
      (action_writes ready values write)

theorem action_pc_nat {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) : (actionPC base).toNat = base.toNat - 128 :=
  BitVec.toNat_sub_of_le (show 128 ≤ base.toNat from Nat.le_trans (by decide) entry.codeBelow)

theorem action_zero_nat {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) :
    (Discv5.Action.RISCV64.target (actionPC base)).toNat = base.toNat - 5664 := by
  unfold Discv5.Action.RISCV64.target
  have below := entry.codeBelow
  rw [BitVec.toNat_sub_of_le (show 5536 ≤ (actionPC base).toNat by rw [action_pc_nat entry]; omega),
    action_pc_nat entry]
  change base.toNat - 128 - 5536 = base.toNat - 5664
  omega

theorem action_resume_nat {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) : (actionResume base).toNat = base.toNat + 58 := by
  have valid := entry.callerValid
  change base.toNat + 124 ≤ 2^64 at valid
  unfold actionResume
  rw [BitVec.toNat_add]
  change (base.toNat + 58) % 2^64 = base.toNat + 58
  exact Nat.mod_eq_of_lt (by omega)

private theorem action_child_code_apart {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) :
    (Discv5.Action.RISCV64.calleeCode (actionPC base)).Disjoint (Discv5.Action.RISCV64.callerCode (actionPC base)) := by
  intro a child caller
  change (Discv5.Action.RISCV64.target (actionPC base)).toNat ≤ a.toNat ∧
    a.toNat < (Discv5.Action.RISCV64.target (actionPC base)).toNat + 16 at child
  change (actionPC base).toNat ≤ a.toNat ∧ a.toNat < (actionPC base).toNat + 120 at caller
  rw [action_zero_nat entry] at child
  rw [action_pc_nat entry] at caller
  have below := entry.codeBelow
  omega

private theorem action_resume_owned {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) : (callerCode base).Contains (actionResume base) := by
  have addr := action_resume_nat entry
  change base.toNat ≤ (actionResume base).toNat ∧ (actionResume base).toNat < base.toNat + 124
  omega

private theorem action_resume_outside_text {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) : ¬Discv5.Action.RISCV64.TextLoan (actionPC base) (actionResume base) := by
  have resume := action_resume_nat entry
  rintro (caller | zero)
  · change (actionPC base).toNat ≤ (actionResume base).toNat ∧
      (actionResume base).toNat < (actionPC base).toNat + 120 at caller
    rw [action_pc_nat entry] at caller
    have below := entry.codeBelow
    omega
  · change (Discv5.Action.RISCV64.target (actionPC base)).toNat ≤ (actionResume base).toNat ∧
      (actionResume base).toNat < (Discv5.Action.RISCV64.target (actionPC base)).toNat + 16 at zero
    rw [action_zero_nat entry] at zero
    have below := entry.codeBelow
    omega

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 850000 in
private theorem action_saved_registers {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (ready : ActionReady p s base (actionStart p s base)) :
    ∀ i < 13, ∃ value, savedGpr (actionStart p s base) i = some value := by
  intro i fit
  by_cases ra : i = 0
  · subst i
    exact ⟨_, ready.link⟩
  by_cases target : i = 2
  · subst i
    exact ⟨_, ready.savedTarget⟩
  by_cases found : i = 3
  · subst i
    exact ⟨_, ready.savedFound⟩
  by_cases scratch : i = 4
  · subst i
    exact ⟨_, ready.savedScratch⟩
  by_cases callerScratch : i = 11
  · subst i
    refine ⟨Discv5.Action.RISCV64.argScratch s, ?_⟩
    simp (config := {decide := true}) only [savedGpr, actionStart, entered, actionArguments, actionSize, lengthUnaligned, savedLength, cachePointer, cacheOffset, cacheHigh, savedEndpoint, savedScratch, writeAdvance, prepared, Gpr.write, read_put_other, read_put]
  have cases : i = 1 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 12 := by omega
  obtain ⟨v, initial⟩ := entry.saved i fit
  have before := (saved_values_equal p s base 13 i).trans initial
  refine ⟨v, ?_⟩
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp (config := {decide := true}) only [savedGpr, actionStart, entered, actionArguments, actionSize, lengthUnaligned, savedLength, cachePointer, cacheOffset, cacheHigh, savedEndpoint, savedScratch, writeAdvance, prepared, Gpr.write, read_put_other, afterSave]
    exact before

theorem action_entry {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) : Discv5.Action.RISCV64.Entry p actual (actionStart p s base) (actionPC base) := by
  have ready := (prepare_action entry).2
  have values := action_memory_values entry
  have sp : stackPointer (actionStart p s base) = (stack s).base := by
    unfold stackPointer
    rw [ready.sp]
    rfl
  have rootSP := stack_nat entry
  have alignment := entry.alignment
  have stackAligned := entry.stackAligned
  have stackLow := entry.stackLower
  have below := entry.codeBelow
  have kind : Discv5.Action.RISCV64.argKind (actionStart p s base) = 1 := by
    unfold Discv5.Action.RISCV64.argKind
    rw [ready.kind]
    rfl
  have size : Discv5.Action.RISCV64.size (actionStart p s base) = length (packetLength p s) := by
    unfold Discv5.Action.RISCV64.size Discv5.Action.RISCV64.argSize
    rw [ready.size, Option.getD_some, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    have small := entry.cacheLimit
    unfold length dataOffset
    omega
  refine { platform := action_boundary entry ready values
           pc := ready.pc
           alignment := by rw [action_pc_nat entry]; omega
           callerValid := entry.actionValid
           childValid := entry.zeroValid
           childBelow := by rw [action_pc_nat entry]; omega
           codeApart := action_child_code_apart entry
           callerLoaded := ?_
           childLoaded := ?_
           stackReg := sp.symm ▸ ready.sp
           stackAligned := by rw [sp, rootSP]; omega
           stackLower := by rw [sp, rootSP]; omega
           stackApart := ?_
           bufferApart := ?_
           scratchReg := values.scratch.symm ▸ ready.scratch
           kindReg := kind.symm ▸ ready.kind
           sizeReg := ?_
           contextValid := by rw [values.scratch]; exact entry.contextValid
           scratchAligned := by rw [values.scratch]; exact entry.scratchAligned
           bufferValid := by rw [values.buffer]; exact entry.bufferValid
           bufferAligned := by rw [values.buffer]; exact entry.bufferAligned
           capacityHeader := values.capacity.trans entry.capacityHeader
           usedFits := by rw [values.used]; exact entry.usedFits
           usedAligned := by rw [values.used]; exact entry.usedAligned
           requestHeader := by rw [size]; unfold length dataOffset Discv5.Action.actionHeader; omega
           requestAligned := by rw [size]; simp [length]
           linkReg := (action_link ready).symm ▸ ready.link
           linkAligned := by rw [action_link ready, action_resume_nat entry]; omega
           linkExecutable := by rw [action_link ready]; exact entry.platform.executable _ (.inl (action_resume_owned entry))
           linkApart := ?_
           saved := action_saved_registers entry ready }
  · intro i hi
    have bound : i < 120 := Nat.lt_of_lt_of_le hi (by decide)
    have own := Discv5.Action.RISCV64.body_span entry.actionValid (off := i) (width := 1) (by omega) 0 (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] at own
    exact (action_readonly entry (.inl (lift_action_text (.inl own)))).trans (entry.actionLoaded i hi)
  · intro i hi
    have bound : i < 16 := by have small : i < 14 := hi; omega
    have own := Discv5.Action.RISCV64.region_span entry.zeroValid (off := i) (n := 1) (by exact Nat.succ_le_of_lt bound) 0 (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] at own
    exact (action_readonly entry (.inl (lift_action_text (.inr own)))).trans (entry.zeroLoaded i hi)
  · intro a owns
    rw [action_stack ready] at owns
    obtain ⟨text, read, buffer⟩ := entry.stackApart a (.inr owns)
    refine ⟨fun h => text (lift_action_text h), fun h => read (action_scratch_read values h), ?_⟩
    simpa only [Discv5.Action.RISCV64.bufferLoan, values.buffer, values.capacity] using buffer
  · intro a owns
    rw [Discv5.Action.RISCV64.bufferLoan, values.buffer, values.capacity] at owns
    obtain ⟨text, read⟩ := entry.bufferApart a owns
    exact ⟨fun h => text (lift_action_text h), fun h => read (action_scratch_read values h)⟩
  · unfold Discv5.Action.RISCV64.argSize
    rw [ready.size]
    rfl
  · rw [action_link ready]
    refine ⟨action_resume_outside_text entry, ?_⟩
    intro owned
    have resume : TextLoan base (actionResume base) := .inl (action_resume_owned entry)
    rcases action_writes ready values owned with stackWrite | bufferWrite
    · exact (entry.stackApart _ stackWrite).1 resume
    · exact (entry.bufferApart _ bufferWrite).1 resume

abbrev CheckedAction := Equal Discv5.Action.RISCV64.requirements

structure ActionReturned (p : Placement) (s t : Machine) (base : Address) : Prop where
  pc : t.regs.get? .PC = some (sitePC base 24)
  sp : t.regs.get? .x2 = some (stack s).base
  target : t.regs.get? .x9 = some (targetPointer s)
  found : t.regs.get? .x18 = some (byteList s)
  scratch : t.regs.get? .x19 = some (cacheLengthWord p s)
  stable : Stable p s t
  present : Discv5.RISCV64.RegisterSlots s t
  result : Discv5.Action.RISCV64.Result p (actionStart p s base) t

theorem action_returned {p : Placement} {s t : Machine} {actual : Nat} {base : Address}
    (action : CheckedAction) (entry : Entry p actual s base) {trace : Discv5.Action.RISCV64.Transcript}
    (done : Discv5.Action.RISCV64.Completed (actionPC base) (actionStart p s base) t trace) :
    ActionReturned p s t base := by
  let a := actionStart p s base
  have ready := (prepare_action entry).2
  have child := action_entry entry
  obtain ⟨pc, sp, saved, kept⟩ := action.abi p actual a (actionPC base) t trace child done
  have safe := action.memorySafety p actual a (actionPC base) t trace child done
  have live : Discv5.RISCV64.RegisterSlots a t := by
    by_cases fits : Discv5.Action.RISCV64.size a ≤ Discv5.Action.RISCV64.available p a
    · obtain ⟨_,_,_,run,frame⟩ := Discv5.Action.RISCV64.successful_run _root_.RISCV64.discv5_zero.equal child fits
      rw [(done.unique child run).1]
      exact frame.present
    · obtain ⟨run,frame⟩ := Discv5.Action.RISCV64.rejected_run child (Nat.lt_of_not_ge fits)
      rw [(done.unique child run).1]
      exact frame.present
  refine ⟨?_, sp.trans ready.sp, ?_, ?_, ?_, ?_, ready.frame.present.trans live, action.reference p actual a (actionPC base) t trace child done⟩
  · rw [action_link ready] at pc
    exact pc
  · exact (saved 2 (by decide)).trans ready.savedTarget
  · exact (saved 3 (by decide)).trans ready.savedFound
  · exact (saved 4 (by decide)).trans ready.savedScratch
  · exact ⟨ready.frame.stable.1.trans (lift_action_kept kept), ready.frame.stable.2.trans safe.2.2⟩

theorem action_run {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (action : CheckedAction) (entry : Entry p actual s base) :
    ∃ t trace, Discv5.Action.RISCV64.Completed (actionPC base) (actionStart p s base) t trace ∧
      trace.length ≤ 8000 ∧ ActionReturned p s t base := by
  obtain ⟨t, trace, done, bound, _⟩ := action.termination p actual (actionStart p s base) (actionPC base) (action_entry entry)
  have ready := (prepare_action entry).2
  have size : Discv5.Action.RISCV64.size (actionStart p s base) = length (packetLength p s) := by
    unfold Discv5.Action.RISCV64.size Discv5.Action.RISCV64.argSize
    rw [ready.size, Option.getD_some, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    have small := entry.cacheLimit
    unfold length dataOffset
    omega
  rw [size] at bound
  have small := entry.cacheLimit
  have fit : length (packetLength p s) ≤ 1336 := by unfold length dataOffset; omega
  exact ⟨t, trace, done, by omega, action_returned action entry done⟩

end Discv5.SendPacket.RISCV64
