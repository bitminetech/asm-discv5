import Proofs.Discv5ENRTextDecodeRISCV64Extents

noncomputable section

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement codeView virtualMemory)
open Discv5.Bucket.RISCV64 (OrdinaryWordWrite slotAddress stackPointer savedGpr patchWord snapshot patch_word_outside)

def changedRegister : Register → Bool
  | .PC | .nextPC | .x2 | .x5 | .x6 | .x7 | .x10 | .x17 | .x28 | .x29 |
    .x1 | .x8 | .x9 | .x18 | .x19 | .x20 | .x21 | .x22 | .x23 | .x24 | .x25 | .x26 | .x27 => true
  | _ => false

def OutputByte (p : Placement) (s : Machine) (output address : Address) : Prop :=
  ∃ i, 8 ≤ i ∧ i < (capacityWord p s output).toNat ∧
    address = p.physical (output + BitVec.ofNat 64 i)

def WritableByte (p : Placement) (s : Machine) (output address : Address) : Prop :=
  StackByte p s address ∨ OutputByte p s output address

structure RamFrame (p : Placement) (initial current : Machine) (output : Address) : Prop where
  registers : ∀ r, changedRegister r = false → current.regs.get? r = initial.regs.get? r
  tags : current.tags = initial.tags
  effects : current.sailOutput = initial.sailOutput
  cycles : current.cycleCount = initial.cycleCount
  choices : current.choiceState = initial.choiceState
  outside : ∀ a, ¬ WritableByte p initial output a →
    current.mem[a.toNat]? = initial.mem[a.toNat]?

theorem RamFrame.refl (p : Placement) (s : Machine) (output : Address) : RamFrame p s s output :=
  ⟨fun _ _ => rfl,rfl,rfl,rfl,rfl,fun _ _ => rfl⟩

theorem RamFrame.writeRegister {p : Placement} {s t : Machine} {out : Address} (frame : RamFrame p s t out)
    (r : Register) (value : RegisterType r) (allowed : changedRegister r = true) :
    RamFrame p s (put t r value) out := by
  refine ⟨?_,frame.tags,frame.effects,frame.cycles,frame.choices,frame.outside⟩
  intro other fixed
  rw [read_put_other _ _ _ _ (by intro eq; subst other; simp [allowed] at fixed)]
  exact frame.registers other fixed

def changedGPR : GPR → Bool
  | .x1 | .x2 | .x5 | .x6 | .x7 | .x8 | .x9 | .x10 | .x17 |
    .x18 | .x19 | .x20 | .x21 | .x22 | .x23 | .x24 | .x25 | .x26 | .x27 | .x28 | .x29 => true
  | _ => false

theorem RamFrame.writeLinear {p : Placement} {s t : Machine} {out : Address} (frame : RamFrame p s t out)
    (r : GPR) (value next : Address) (allowed : changedGPR r = true) :
    RamFrame p s (linear t r value next) out := by
  unfold linear
  apply RamFrame.writeRegister _ .PC next rfl
  have staged := frame.writeRegister .nextPC next rfl
  cases r <;> try contradiction
  all_goals exact staged.writeRegister _ _ rfl

theorem RamFrame.branch {p : Placement} {s t : Machine} {out : Address} (frame : RamFrame p s t out)
    (fall target : Address) (take : Prop) [Decidable take] :
    let staged := put t .nextPC fall
    RamFrame p s (if take then put (put staged .nextPC target) .PC target else put staged .PC fall) out := by
  dsimp only
  split
  · exact ((frame.writeRegister .nextPC fall rfl).writeRegister .nextPC target rfl).writeRegister .PC target rfl
  · exact (frame.writeRegister .nextPC fall rfl).writeRegister .PC fall rfl

private theorem patch_word_keeps {p : Placement} {s t : Machine} {out : Address}
    (frame : RamFrame p s t out) (physical value : Address)
    (granted : ∀ i < 8, WritableByte p s out (physical + BitVec.ofNat 64 i)) :
    RamFrame p s (patchWord t physical value) out := by
  have regs := Discv5.Bucket.RISCV64.word_regs t physical value
  have fields (widths : List Nat) (u : Machine) :
      let after := widths.foldl
        (fun m i => Discv5.StoreBE.RISCV64.patchRAM m (physical+BitVec.ofNat 64 i) ((value >>> (8 * i)).setWidth 8)) u
      after.tags = u.tags ∧ after.sailOutput = u.sailOutput ∧
        after.cycleCount = u.cycleCount ∧ after.choiceState = u.choiceState := by
    induction widths generalizing u with
    | nil => exact ⟨rfl,rfl,rfl,rfl⟩
    | cons i more ih =>
      exact ih (Discv5.StoreBE.RISCV64.patchRAM u (physical+BitVec.ofNat 64 i) ((value >>> (8 * i)).setWidth 8))
  have stable : (patchWord t physical value).tags = t.tags ∧
      (patchWord t physical value).sailOutput = t.sailOutput ∧
      (patchWord t physical value).cycleCount = t.cycleCount ∧
      (patchWord t physical value).choiceState = t.choiceState := fields (List.range 8) t
  refine ⟨fun r h => by rw [regs]; exact frame.registers r h,stable.1.trans frame.tags,
    stable.2.1.trans frame.effects,stable.2.2.1.trans frame.cycles,stable.2.2.2.trans frame.choices,?_⟩
  intro a outside
  exact (patch_word_outside (s:=t) (physical:=physical) (value:=value) (addr:=a)
    (fun i hi eq => outside (eq.symm ▸ granted i hi))).trans (frame.outside a outside)

theorem spill_frame (p : Placement) (s : Machine) (base output : Address) (n : Nat) (limit : n ≤ 13) :
    RamFrame p s (spilled p s base n) output := by
  induction n with
  | zero =>
    exact (((RamFrame.refl p s output).writeRegister .nextPC _ rfl).writeRegister .x2 _ rfl).writeRegister .PC _ rfl
  | succ n ih =>
    have before := (ih (by omega)).writeRegister .nextPC (Discv5.Bucket.RISCV64.slotPC base (n+1)) rfl
    have wrote := patch_word_keeps before (p.physical (slotAddress s n)) (snapshot s n)
      (fun i hi => .inl ⟨n,by omega,i,hi,rfl⟩)
    exact wrote.writeRegister .PC _ rfl

/-- OS and hardware assumptions for an ordinary Linux user process. Stable
translation and permissions are expressed only on the caller's leased windows. -/
structure LinuxPlatform (p : Placement) (s : Machine) (base input output : Address) : Prop where
  extents : EntryExtents p s base input output
  entryAlignment : base.toNat % 4 = 0
  image : CodeLoaded p base s
  user : s.regs.get? .cur_privilege = some .User
  disjoint : ∀ a, ((textRegion base).Contains a ∨ (inputRegion p s input).Contains a ∨
    ∃ i < 8, a = output + BitVec.ofNat 64 i) →
    ¬ WritableByte p s output (p.physical a)
  profile : ∀ t, RamFrame p s t output →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧
    (currentlyEnabled .Ext_M).run t = .ok true t ∧
    (∃ e, (currentlyEnabled .Ext_Zmmul).run t = .ok e t) ∧
    (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  fetch : ∀ t, RamFrame p s t output → ∀ a width, (width = 2 ∨ width = 4) →
    Span (textRegion base) a width → ReadAt (codeView p t) t a (p.physical a) width (.InstructionFetch ())
  stackWrite : ∀ t, RamFrame p s t output → ∀ a, Span (scratchRegion s) a 8 → a.toNat % 8 = 0 →
    OrdinaryWordWrite t a (p.physical a)
  read : ∀ t, RamFrame p s t output → ∀ a width, (width = 1 ∨ width = 8) →
    a.toNat % width = 0 →
    (Span (inputRegion p s input) a width ∨ (a = output ∧ width = 8) ∨ Span (scratchRegion s) a width) →
    ReadBoundary p t a width

theorem LinuxPlatform.virtualInput {p : Placement} {s t : Machine} {base input output a : Address}
    (platform : LinuxPlatform p s base input output) (frame : RamFrame p s t output)
    (inside : (inputRegion p s input).Contains a) :
    virtualMemory p t a = virtualMemory p s a :=
  congrArg (fun value : Option (BitVec 8) => value.getD 0)
    (frame.outside _ (platform.disjoint a (.inr (.inl inside))))

theorem LinuxPlatform.inputWords {p : Placement} {s t : Machine} {base input output : Address}
    (platform : LinuxPlatform p s base input output) (frame : RamFrame p s t output) :
    countWord p t input = countWord p s input ∧ textOffset p t input = textOffset p s input := by
  have ext := input_header_span platform.extents
  constructor
  · apply mapped_bytes_equal 8
    intro i hi
    apply platform.virtualInput frame
    have pos := ext (8 + i) (by omega)
    rw [BitVec.ofNat_add,← BitVec.add_assoc,show BitVec.ofNat 64 8 = 8#64 from rfl] at pos
    have merged : input+8#64+8#64 = input+16#64 := by rw [BitVec.add_assoc]; rfl
    rw [merged] at pos
    exact pos
  · apply mapped_bytes_equal 8
    intro i hi
    exact platform.virtualInput frame (ext i (by omega))

theorem LinuxPlatform.outputWord {p : Placement} {s t : Machine} {base input output : Address}
    (platform : LinuxPlatform p s base input output) (frame : RamFrame p s t output) :
    capacityWord p t output = capacityWord p s output := by
  apply mapped_bytes_equal 8
  intro i hi
  exact congrArg (fun value : Option (BitVec 8) => value.getD 0)
    (frame.outside _ (platform.disjoint _ (.inr (.inr ⟨i,hi,rfl⟩))))

theorem LinuxPlatform.codeLoaded {p : Placement} {s t : Machine} {base input output : Address}
    (platform : LinuxPlatform p s base input output) (frame : RamFrame p s t output) :
    CodeLoaded p base t := by
  intro i hit
  let a := base + BitVec.ofNat 64 i
  have size : i < (textRegion base).size := by
    change i < 440
    simpa only [show Image.strictRISCV64Bytes.length = 440 by decide +kernel] using hit
  have inside : (textRegion base).Contains a := by
    have span := slice_span platform.extents.code i 1 (by omega)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] using span 0 (by decide)
  have unchanged := frame.outside (p.physical a) (platform.disjoint a (.inl inside))
  change virtualMemory p t a = _
  have bytes : virtualMemory p t a = virtualMemory p s a :=
    congrArg (fun value : Option (BitVec 8) => value.getD 0) unchanged
  exact bytes.trans (platform.image i hit)

theorem LinuxPlatform.execution {p : Placement} {s t : Machine} {base input output : Address}
    (platform : LinuxPlatform p s base input output) (frame : RamFrame p s t output) :
    ExecutionBoundary p t base := by
  obtain ⟨compressed,multiply,zmmul,landing⟩ := platform.profile t frame
  exact ⟨⟨platform.entryAlignment,platform.extents.code,compressed,platform.fetch t frame⟩,
    platform.codeLoaded frame,multiply,zmmul,landing⟩

theorem stack_slot_aligned {p : Placement} {s : Machine} {base input output : Address}
    (h : EntryExtents p s base input output) (i : Nat) (fits : i < 13) :
    (slotAddress s i).toNat % 8 = 0 := by
  have enough : 112#64 ≤ stackPointer s := h.stackSize
  have aligned := h.stackAligned
  have stackTop := (stackPointer s).isLt
  change 112 ≤ (stackPointer s).toNat at enough
  unfold slotAddress Discv5.Bucket.RISCV64.stack
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
  rw [BitVec.toNat_sub_of_le (show 112#64 ≤ stackPointer s from enough)]
  change (((stackPointer s).toNat - 112 + (8 * i) % 2^64) % 2^64) % 8 = 0
  rw [Nat.mod_eq_of_lt (show 8 * i < 2^64 by omega),Nat.mod_eq_of_lt (show (stackPointer s).toNat - 112 + 8 * i < 2^64 by omega)]
  omega

theorem prologue_from_platform {p : Placement} {s : Machine} {base input output : Address}
    (platform : LinuxPlatform p s base input output)
    (pc : s.regs.get? .PC = some base) (sp : s.regs.get? .x2 = some (stackPointer s))
    (saved : ∀ i < 13, (savedGpr s i).isSome) : PrologueGrant p s base := by
  refine ⟨platform.execution (.refl _ _ _),pc,sp,saved,?_,stack_slot_aligned platform.extents,?_⟩
  · intro i fit
    exact platform.execution (spill_frame p s base output i (by omega))
  · intro i fit
    have frame := (spill_frame p s base output i (by omega)).writeRegister .nextPC
      (Discv5.Bucket.RISCV64.slotPC base (i+1)) rfl
    exact platform.stackWrite _ frame _ (scratch_slot_span platform.extents i fit)
      (stack_slot_aligned platform.extents i fit)

end Discv5.ENRTextDecode.RISCV64
