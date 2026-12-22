import Proofs.Discv5SessionPutRISCV64PatchSail

namespace Discv5.SessionPut.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.SessionFind.RISCV64 (volatile Kept)

open Discv5.RISCV64 (RegistersPresent)

structure RegisterFrame (s t : Machine) : Prop where
  kept : Kept s t
  memory : t.mem = s.mem
  present : RegistersPresent s t

theorem RegisterFrame.refl (s : Machine) : RegisterFrame s s := ⟨Kept.refl s, rfl, .refl _⟩

theorem RegisterFrame.trans {s t u : Machine} (a : RegisterFrame s t) (b : RegisterFrame t u) :
    RegisterFrame s u := ⟨a.1.trans b.1, b.2.trans a.2, a.present.trans b.present⟩

theorem RegisterFrame.observe {p : Placement} {s t u : Machine}
    (previous : ObserveFrame p s t) (next : RegisterFrame t u) : ObserveFrame p s u := by
  refine ⟨⟨previous.1.1.trans next.1, previous.1.2.trans (.same next.2)⟩, ?_,
    RegistersPresent.trans previous.present next.present⟩
  intro address outside
  rw [next.2]
  exact previous.2 address outside

def FramedAction {E A : Type} (action : EStateM E Machine A) : Prop :=
  ∀ s a t, action.run s = .ok a t → RegisterFrame s t

theorem framed_pure {E A : Type} (a : A) : FramedAction (pure a : EStateM E Machine A) := by
  intro s v t eq
  cases eq
  exact .refl _

theorem framed_bind {E A B : Type} {action : EStateM E Machine A}
    {continuation : A → EStateM E Machine B}
    (first : FramedAction action) (second : ∀ a, FramedAction (continuation a)) :
    FramedAction (action >>= continuation) := by
  intro s a t eq
  have bind : (action >>= continuation).run s =
      match action.run s with
      | .ok a u => (continuation a).run u
      | .error err u => .error err u := by
    simp only [EStateM.run, Bind.bind, EStateM.bind]
    cases action s <;> rfl
  rw [bind] at eq
  cases result : action.run s with
  | error => rw [result] at eq; cases eq
  | ok x u =>
    rw [result] at eq
    exact (first _ _ _ result).trans (second _ _ _ _ eq)

theorem read_result (r : Register) (m : Machine) : (readReg r : SailM (RegisterType r)).run m =
    match m.regs.get? r with
    | some x => .ok x m
    | none => .error .Unreachable m := by
  unfold LeanRV64D.readReg PreSail.readReg
  simp only [EStateM.run, Bind.bind, EStateM.bind]
  have getMachine : (get : SailM Machine) m = .ok m m := rfl
  rw [getMachine]
  simp only
  cases m.regs.get? r <;> rfl

theorem framed_read (r : Register) : FramedAction (readReg r : SailM (RegisterType r)) := by
  intro s a t eq
  rw [read_result] at eq
  split at eq <;> cases eq
  exact .refl _

theorem framed_write (r : Register) (data : RegisterType r) (allowed : volatile r = true) :
    FramedAction (writeReg r data : SailM PUnit) := by
  intro s a t eq
  change EStateM.Result.ok PUnit.unit (put s r data) = .ok a t at eq
  cases eq
  refine ⟨⟨?_, rfl, rfl, rfl, rfl⟩, rfl, (RegistersPresent.refl s).write r data⟩
  intro other fixed
  apply read_put_other
  intro eq
  subst other
  simp [allowed] at fixed

theorem framed_read_x (r : regidx) : FramedAction (rX_bits r) := by
  cases r with
  | Regidx i =>
    unfold rX_bits rX
    apply framed_bind
    · split <;> first | exact framed_pure _ | exact framed_read _
    · intro x
      exact framed_pure _

def gprWriteAllowed : BitVec 5 → Bool
  | 0 | 1 | 2 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 => true
  | _ => false

private theorem framed_callback (r : regidx) (data : BitVec 64) :
    FramedAction (xreg_write_callback r data) := by
  unfold xreg_write_callback
  apply framed_bind
  · unfold reg_name_forwards
    cases r
    split <;> exact framed_pure _
  · intro _
    exact framed_pure _

theorem framed_write_x (r : BitVec 5) (data : BitVec 64) (allowed : gprWriteAllowed r = true) :
    FramedAction (wX_bits (.Regidx r) data) := by
  unfold gprWriteAllowed at allowed
  split at allowed <;> first
    | contradiction
    | (apply framed_bind (framed_write _ _ (by decide)); intro _; first | exact framed_callback _ _ | exact framed_pure _)
    | exact framed_pure _

theorem framed_immediate (imm : BitVec 12) (rs : regidx) (rd : BitVec 5) (op : iop)
    (allowed : gprWriteAllowed rd = true) :
    FramedAction (execute_ITYPE imm rs (.Regidx rd) op) := by
  cases op <;> unfold execute_ITYPE <;>
    repeat' first | exact framed_pure _ | exact framed_read_x _ |
      exact framed_write_x _ _ allowed | apply framed_bind | intro

theorem framed_register (rs rt : regidx) (rd : BitVec 5) (op : rop)
    (allowed : gprWriteAllowed rd = true) :
    FramedAction (execute_RTYPE rs rt (.Regidx rd) op) := by
  cases op <;> unfold execute_RTYPE <;>
    repeat' first | exact framed_pure _ | exact framed_read_x _ |
      exact framed_write_x _ _ allowed | apply framed_bind | intro

theorem framed_upper (imm : BitVec 20) (rd : BitVec 5) (op : uop)
    (allowed : gprWriteAllowed rd = true) :
    FramedAction (execute_UTYPE imm (.Regidx rd) op) := by
  cases op <;> unfold execute_UTYPE <;>
    repeat' first | exact framed_pure _ | exact framed_read _ |
      exact framed_write_x _ _ allowed | apply framed_bind | intro

def PureRead {E A : Type} (action : EStateM E Machine A) : Prop :=
  ∀ s a t, action.run s = .ok a t → t = s

theorem pure_read_pure {E A : Type} (a : A) : PureRead (pure a : EStateM E Machine A) := by
  intro s b t eq
  cases eq
  rfl

theorem pure_read_bind {E A B : Type} {action : EStateM E Machine A}
    {continuation : A → EStateM E Machine B}
    (first : PureRead action) (second : ∀ a, PureRead (continuation a)) :
    PureRead (action >>= continuation) := by
  intro s a t eq
  have bind : (action >>= continuation).run s =
      match action.run s with
      | .ok a u => (continuation a).run u
      | .error err u => .error err u := by
    simp only [EStateM.run, Bind.bind, EStateM.bind]
    cases action s <;> rfl
  rw [bind] at eq
  cases result : action.run s with
  | error => rw [result] at eq; cases eq
  | ok x u =>
    rw [result] at eq
    exact (second _ _ _ _ eq).trans (first _ _ _ result)

theorem pure_read_register (r : Register) : PureRead (readReg r : SailM (RegisterType r)) := by
  intro s a t eq
  rw [read_result] at eq
  split at eq <;> cases eq
  rfl

theorem pure_read_x (r : regidx) : PureRead (rX_bits r) := by
  cases r with
  | Regidx i =>
    unfold rX_bits rX
    apply pure_read_bind
    · split <;> first | exact pure_read_pure _ | exact pure_read_register _
    · intro x
      exact pure_read_pure _

theorem run_bind_success {E A B : Type} {s t : Machine} {action : EStateM E Machine A}
    {continuation : A → EStateM E Machine B} {value : B}
    (run : (action >>= continuation).run s = .ok value t) :
    ∃ x u, action.run s = .ok x u ∧ (continuation x).run u = .ok value t := by
  have bind : (action >>= continuation).run s =
      match action.run s with
      | .ok a u => (continuation a).run u
      | .error err u => .error err u := by
    simp only [EStateM.run, Bind.bind, EStateM.bind]
    cases action s <;> rfl
  rw [bind] at run
  cases result : action.run s with
  | error => rw [result] at run; cases run
  | ok x u =>
    rw [result] at run
    exact ⟨x, u, rfl, run⟩

end Discv5.SessionPut.RISCV64
