import Proofs.Discv5WakeupRISCV64ActionLoans

namespace Discv5.Wakeup.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer OrdinaryWordWrite)

set_option maxRecDepth 14500
set_option maxHeartbeats 3000000

/-- Caller-owned regions available during the nested action call. -/
def CallWrite (p : Placement) (s : Machine) (a : Address) : Prop :=
  (nestedStack s).Contains a ∨ (outputLoan p s).Contains a

def CallRead (p : Placement) (s : Machine) (a : Address) : Prop :=
  (Discv5.Action.RISCV64.scratchLoan s).Contains a ∨ CallWrite p s a

def callVolatile : Register → Bool
  | .x12 | .x13 | .x14 | .x17 => true
  | other => Discv5.Action.RISCV64.volatile other

structure CallKept (s t : Machine) : Prop where
  registers : ∀ r, callVolatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState

def CallStable (p : Placement) (s t : Machine) : Prop := CallKept s t ∧ RAMFrame p.ordinary s t

theorem CallKept.trans {s t u : Machine} (h : CallKept s t) (k : CallKept t u) : CallKept s u :=
  ⟨fun r fixed => (k.registers r fixed).trans (h.registers r fixed), k.tags.trans h.tags,
    k.effects.trans h.effects, k.cycles.trans h.cycles, k.choices.trans h.choices⟩

private theorem wake_to_call {s t : Machine} (h : Kept s t) : CallKept s t := by
  refine ⟨?_, h.tags, h.effects, h.cycles, h.choices⟩
  intro r fixed
  apply h.registers r
  cases r <;> simp_all [callVolatile, volatile, Discv5.Action.RISCV64.volatile,
    Discv5.Bucket.RISCV64.volatile]

/-- Platform grants stated at wakeup entry for the nested action and zero code. -/
structure CallBoundary (p : Placement) (s : Machine) (base : Address) : Prop where
  profile : ∀ t, CallKept s t →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧ (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  fetch : ∀ t, CallStable p s t → ∀ a n, (n = 2 ∨ n = 4) →
    (Span (Discv5.Action.RISCV64.callerCode (target base)) a n ∨
     Span (Discv5.Action.RISCV64.calleeCode (target base)) a n) →
    ReadAt (view p t) t a (p.physical a) n (.InstructionFetch ())
  readWord : ∀ t, CallStable p s t → ∀ a, (∀ i < 8, CallRead p s (a + BitVec.ofNat 64 i)) →
    a.toNat % 8 = 0 → ReadAt (view p t) t a (p.physical a) 8 (.Load .Data)
  writeWord : ∀ t, CallStable p s t → ∀ a, (∀ i < 8, CallWrite p s (a + BitVec.ofNat 64 i)) →
    a.toNat % 8 = 0 → OrdinaryWordWrite t a (p.physical a)
  writeByte : ∀ t, CallStable p s t → ∀ a, CallWrite p s a → Discv5.StoreBE.RISCV64.OrdinaryByteWrite t a (p.physical a)
  readAddress : ∀ t, CallStable p s t → ∀ a, CallRead p s a →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  dataProfile : ∀ t, CallStable p s t → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    (translationMode .User).run t = .ok mode t
  execGrant : ∀ a, Discv5.Action.RISCV64.TextLoan (target base) a → p.executable a
  readGrant : ∀ a, CallRead p s a → p.readable a
  writeGrant : ∀ a, CallWrite p s a → p.writable a
  normal : ∀ a, CallWrite p s a → p.ordinary (p.physical a)
  contiguous : ∀ a, (∀ i < 8, CallWrite p s (a + BitVec.ofNat 64 i)) → a.toNat % 8 = 0 → ∀ i < 8,
    p.physical (a + BitVec.ofNat 64 i) = p.physical a + BitVec.ofNat 64 i
  readBlind : ∀ a b, Discv5.Action.RISCV64.TextLoan (target base) a ∨
    (Discv5.Action.RISCV64.scratchLoan s).Contains a → CallWrite p s b → p.physical a ≠ p.physical b
  writeDistinct : ∀ a b, CallWrite p s a → CallWrite p s b → p.physical a = p.physical b → a = b

private theorem lift_call_kept {s t : Machine} (h : Discv5.Action.RISCV64.Kept s t) : CallKept s t := by
  refine ⟨?_, h.tags, h.effects, h.cycles, h.choices⟩
  intro r unchanged
  apply h.registers r
  cases r <;> simp_all [callVolatile, Discv5.Action.RISCV64.volatile, Discv5.Bucket.RISCV64.volatile]

theorem call_boundary {p : Placement} {initial before : Machine} {base : Address}
    (entry : FrameEntry p initial base) (platform : CallBoundary p initial base)
    (frame : Frame p initial before)
    (sp : Gpr.read before .sp = some (stack initial).base)
    (arg : Gpr.read before .a0 = some (scratch initial))
    (buffer : Discv5.Action.RISCV64.bufferLoan p before = outputLoan p initial) :
    Discv5.Action.RISCV64.Boundary p before (target base) := by
  have stackEq : stack before = nestedStack initial := by
    unfold stack nestedStack stackPointer
    change before.regs.get? .x2 = _ at sp
    rw [sp]
    rfl
  have scratchEq : Discv5.Action.RISCV64.scratchLoan before = Discv5.Action.RISCV64.scratchLoan initial := by
    unfold Discv5.Action.RISCV64.scratchLoan Discv5.Action.RISCV64.scratchField Discv5.Action.RISCV64.argScratch
    change before.regs.get? .x10 = _ at arg
    rw [arg]
    rfl
  have writes (a : Address) (h : Discv5.Action.RISCV64.CanWrite p before a) : CallWrite p initial a := by
    rcases h with h | h
    · exact .inl (stackEq ▸ h)
    · exact .inr (buffer ▸ h)
  have reads (a : Address) (h : Discv5.Action.RISCV64.CanRead p before a) : CallRead p initial a := by
    rcases h with h | h
    · exact .inl (scratchEq ▸ h)
    · exact .inr (writes a h)
  have stable (t : Machine) (h : Discv5.Action.RISCV64.Stable p before t) : CallStable p initial t :=
    ⟨(wake_to_call frame.stable.1).trans (lift_call_kept h.1), frame.stable.2.trans h.2⟩
  refine { user := (frame.stable.1.registers _ (by decide)).trans entry.platform.user
           profile := ?_
           fetch := fun t h => platform.fetch t (stable t h)
           readWord := fun t h a grant => platform.readWord t (stable t h) a (fun i hi => reads _ (grant i hi))
           writeWord := fun t h a grant => platform.writeWord t (stable t h) a (fun i hi => writes _ (grant i hi))
           writeByte := fun t h a grant => platform.writeByte t (stable t h) a (.inr (buffer ▸ grant))
           readAddress := fun t h a grant => platform.readAddress t (stable t h) a (reads a grant)
           dataProfile := fun t h => platform.dataProfile t (stable t h)
           execGrant := platform.execGrant
           readGrant := fun a grant => platform.readGrant a (reads a grant)
           writeGrant := fun a grant => platform.writeGrant a (writes a grant)
           normal := fun a grant => platform.normal a (writes a grant)
           contiguous := fun a grant => platform.contiguous a (fun i hi => writes _ (grant i hi))
           readBlind := ?_
           writeDistinct := fun a b ha hb => platform.writeDistinct a b (writes a ha) (writes b hb) }
  · intro t h
    exact platform.profile t ((wake_to_call frame.stable.1).trans (lift_call_kept h))
  · intro a b h w
    exact platform.readBlind a b (h.elim Or.inl (fun h => .inr (scratchEq ▸ h))) (writes b w)

end Discv5.Wakeup.RISCV64
