import Proofs.Discv5WakeupRISCV64
import Proofs.Discv5ActionRISCV64Execute

namespace Discv5.Wakeup.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer patchWord OrdinaryWordWrite)

abbrev readWord := Discv5.Action.RISCV64.readWord

def scratch (s : Machine) : Address := Discv5.Action.RISCV64.argScratch s
def stateField (s : Machine) : Address := scratch s + 8#64
def statePointer (p : Placement) (s : Machine) : Address := readWord p s (stateField s)
def timerDescriptor (s : Machine) : Region := ⟨stateField s, 8⟩
def timerState (p : Placement) (s : Machine) : Region := ⟨statePointer p s, 233136 + 32*152⟩
def nestedStack (s : Machine) : Region := ⟨(Discv5.Bucket.RISCV64.stack s).base - 112#64, 112⟩
def outputLoan (p : Placement) (s : Machine) : Region := Discv5.Action.RISCV64.bufferLoan p s

def CanRead (p : Placement) (s : Machine) (a : Address) : Prop :=
  (stack s).Contains a ∨ (timerDescriptor s).Contains a ∨ (timerState p s).Contains a

def CanWrite (p : Placement) (s : Machine) (a : Address) : Prop :=
  (stack s).Contains a ∨ (outputLoan p s).Contains a

def volatile : Register → Bool
  | .PC | .nextPC | .x1 | .x2 | .x5 | .x6 | .x7 | .x8 | .x9 | .x10 | .x11 |
    .x12 | .x13 | .x14 | .x17 | .x26 => true
  | _ => false

structure Kept (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState

def Stable (p : Placement) (s t : Machine) : Prop := Kept s t ∧ RAMFrame p.ordinary s t

def Loaded (p : Placement) (s : Machine) (base : Address) : Prop :=
  ∀ i < image.length, (view p s).byteAt (base + BitVec.ofNat 64 i) = image[i]!.toBitVec

structure Boundary (p : Placement) (s : Machine) (base : Address) : Prop where
  user : s.regs.get? .cur_privilege = some .User
  profile : ∀ t, Stable p s t →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧ (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  fetch : ∀ t, Stable p s t → ∀ a n, (n = 2 ∨ n = 4) → Span (callerCode base) a n →
    ReadAt (view p t) t a (p.physical a) n (.InstructionFetch ())
  readWord : ∀ t, Stable p s t → ∀ a, Span (stack s) a 8 ∨
    Span (timerDescriptor s) a 8 ∨ Span (timerState p s) a 8 →
    a.toNat % 8 = 0 → ReadAt (view p t) t a (p.physical a) 8 (.Load .Data)
  readByte : ∀ t, Stable p s t → ∀ a, (timerState p s).Contains a →
    ReadAt (view p t) t a (p.physical a) 1 (.Load .Data)
  readAddress : ∀ t, Stable p s t → ∀ a, CanRead p s a →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  dataProfile : ∀ t, Stable p s t → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    (translationMode .User).run t = .ok mode t
  writeWord : ∀ t, Stable p s t → ∀ a, (∀ i < 8, CanWrite p s (a + BitVec.ofNat 64 i)) →
    a.toNat % 8 = 0 → OrdinaryWordWrite t a (p.physical a)
  execGrant : ∀ a, (callerCode base).Contains a → p.executable a
  readGrant : ∀ a, CanRead p s a → p.readable a
  writeGrant : ∀ a, CanWrite p s a → p.writable a
  normal : ∀ a, CanWrite p s a → p.ordinary (p.physical a)
  contiguous : ∀ a, (∀ j < 8, CanWrite p s (a + BitVec.ofNat 64 j)) → a.toNat % 8 = 0 →
    ∀ i < 8, p.physical (a + BitVec.ofNat 64 i) = p.physical a + BitVec.ofNat 64 i
  codeBlind : ∀ a b, (callerCode base).Contains a → CanWrite p s b → p.physical a ≠ p.physical b
  nestedCodeBlind : ∀ a b, (callerCode base).Contains a → (nestedStack s).Contains b → p.physical a ≠ p.physical b
  nestedStackBlind : ∀ a b, (nestedStack s).Contains a → (stack s).Contains b → p.physical a ≠ p.physical b
  stackBlind : ∀ a b, (timerDescriptor s).Contains a ∨ (timerState p s).Contains a ∨
    (Discv5.Action.RISCV64.scratchLoan s).Contains a ∨ (outputLoan p s).Contains a →
    (stack s).Contains b → p.physical a ≠ p.physical b
  writeDistinct : ∀ a b, CanWrite p s a → CanWrite p s b → p.physical a = p.physical b → a = b

structure FrameEntry (p : Placement) (s : Machine) (base : Address) : Prop where
  platform : Boundary p s base
  pc : s.regs.get? .PC = some base
  alignment : base.toNat % 4 = 0
  callerValid : (callerCode base).Valid
  loaded : Loaded p s base
  stackReg : s.regs.get? .x2 = some (stackPointer s)
  stackAligned : (stackPointer s).toNat % 16 = 0
  stackLower : 112 ≤ (stackPointer s).toNat
  linkReg : s.regs.get? .x1 = some (link s)
  linkAligned : (link s).toNat % 2 = 0
  linkExecutable : p.executable (link s)
  linkOutside : ¬ (callerCode base).Contains (link s)
  scratchReg : s.regs.get? .x10 = some (scratch s)
  descriptorValid : (timerDescriptor s).Valid
  descriptorAligned : (stateField s).toNat % 8 = 0
  stateValid : (timerState p s).Valid
  stateAligned : (statePointer p s).toNat % 8 = 0

def OwnsPhysical (p : Placement) (s : Machine) (phys : Address) : Prop :=
  ∃ a, (CanWrite p s a ∨ (nestedStack s).Contains a) ∧ p.physical a = phys

structure Frame (p : Placement) (s t : Machine) : Prop where
  stable : Stable p s t
  outside : ∀ phys, ¬ OwnsPhysical p s phys → t.mem[phys.toNat]? = s.mem[phys.toNat]?

theorem Kept.refl (s : Machine) : Kept s s := ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩

theorem Kept.trans {s t u : Machine} (first : Kept s t) (second : Kept t u) : Kept s u :=
  ⟨fun r unchanged => (second.registers r unchanged).trans (first.registers r unchanged),
    second.tags.trans first.tags, second.effects.trans first.effects, second.cycles.trans first.cycles,
    second.choices.trans first.choices⟩

theorem Frame.refl (p : Placement) (s : Machine) : Frame p s s :=
  ⟨⟨Kept.refl s, RAMFrame.refl _ _⟩, fun _ _ => rfl⟩

theorem Frame.put {p : Placement} {s t : Machine} (frame : Frame p s t)
    (r : Register) (value : RegisterType r) (writes : volatile r = true) : Frame p s (put t r value) := by
  refine ⟨⟨frame.stable.1.trans ⟨?_, rfl, rfl, rfl, rfl⟩, frame.stable.2⟩, frame.outside⟩
  intro other unchanged
  apply read_put_other
  intro eq
  subst other
  simp [writes] at unchanged

theorem Frame.write {p : Placement} {s t : Machine} {base a w : Address}
    (entry : FrameEntry p s base) (frame : Frame p s t)
    (owned : ∀ i < 8, CanWrite p s (a + BitVec.ofNat 64 i)) (aligned : a.toNat % 8 = 0) :
    Frame p s (patchWord t (p.physical a) w) := by
  have back (i : Nat) (fit : i < 8) := entry.platform.contiguous a owned aligned i fit
  have ram := Discv5.Bucket.RISCV64.patch_word_frame (s := t) (physical := p.physical a) (value := w)
    (fun i fit => by rw [← back i fit]; exact entry.platform.normal _ (owned i fit))
  have kept (indices : List Nat) (start : Machine) :
      Kept start (indices.foldl (fun m i => Discv5.StoreBE.RISCV64.patchRAM m
        (p.physical a + BitVec.ofNat 64 i) ((w >>> (8 * i)).setWidth 8)) start) := by
    induction indices generalizing start with
    | nil => exact Kept.refl _
    | cons i tail ih =>
      have one : Kept start (Discv5.StoreBE.RISCV64.patchRAM start
          (p.physical a + BitVec.ofNat 64 i) ((w >>> (8 * i)).setWidth 8)) :=
        ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
      exact one.trans (ih _)
  refine ⟨⟨frame.stable.1.trans (kept _ _), frame.stable.2.trans ram⟩, ?_⟩
  intro phys outside
  have same := Discv5.Bucket.RISCV64.patch_word_outside (s := t) (physical := p.physical a) (value := w)
    (addr := phys) (fun i hi eq => outside ⟨_, .inl (owned i hi), (back i hi).trans eq.symm⟩)
  exact same.trans (frame.outside _ outside)

end Discv5.Wakeup.RISCV64
