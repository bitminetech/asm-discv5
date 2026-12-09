import Requirements.Discv5EmitFoundX86_64

namespace Discv5.EmitFound.X86_64
open X86 Discv5.Baseline

def Protected (s : Cpu) (a : Address) : Prop :=
  (∃ r ∈ readRegions s, r.Contains a) ∨ LocalWrite s a ∨ (Discv5.Action.X86_64.loan s).Contains a

def Reborrowed (s u : Cpu) : Prop := ∀ a, Protected s a → s.mem.read a = u.mem.read a

def BodyGranted (g : Grants) (s : Cpu) (e : Access) : Prop :=
  (∀ i < e.width, let p := e.pc + BitVec.ofNat 64 i
    (callerCode s).Contains p ∧ g.executable p ∧ canonical p = true) ∧
  (∀ a w, e.read = some (a,w) → ∀ i < w, let p := a + BitVec.ofNat 64 i
    ((stack s).Contains p ∨ (returnSlot s).Contains p ∨ (headerLoan s).Contains p) ∧ g.readable p ∧ canonical p = true) ∧
  ∀ a w, e.write = some (a,w) → ∀ i < w, let p := a + BitVec.ofNat 64 i
    ((stack s).Contains p ∨ (actionBytes s).Contains p) ∧ g.writable p ∧ canonical p = true

def NestedActionGranted (g : Grants) (s : Cpu) (e : Access) : Prop :=
  (∀ i < e.width, let p := e.pc + BitVec.ofNat 64 i
    (actionCode s).Contains p ∧ g.executable p ∧ canonical p = true) ∧
  (∀ a w, e.read = some (a,w) → ∀ i < w, let p := a + BitVec.ofNat 64 i
    ((actionStack s).Contains p ∨ (stack s).Contains p ∨
      (Discv5.Action.X86_64.scratchLoan s).Contains p ∨ (Discv5.Action.X86_64.loan s).Contains p) ∧
    g.readable p ∧ canonical p = true) ∧
  ∀ a w, e.write = some (a,w) → ∀ i < w, let p := a + BitVec.ofNat 64 i
    ((actionStack s).Contains p ∨ (Discv5.Action.X86_64.loan s).Contains p) ∧ g.writable p ∧ canonical p = true

def NestedZeroGranted (g : Grants) (s : Cpu) (e : Discv5.Zero.X86_64.Observation) : Prop :=
  (∀ i < e.width, let p := e.fetch + BitVec.ofNat 64 i
    (zeroCode s).Contains p ∧ g.executable p ∧ canonical p = true) ∧
  (∀ a w, e.read = some (a,w) → ∀ i < w, let p := a + BitVec.ofNat 64 i
    (actionStack s).Contains p ∧ g.readable p ∧ canonical p = true) ∧
  ∀ a, e.write = some a → (Discv5.Action.X86_64.loan s).Contains a ∧ g.writable a ∧ canonical a = true

def NestedCopyGranted (g : Grants) (s : Cpu) (e : Discv5.Copy.X86_64.Observation) : Prop :=
  (∀ i < e.width, let p := e.fetch + BitVec.ofNat 64 i
    (copyCode s).Contains p ∧ g.executable p) ∧
  (∀ a w, e.read = some (a,w) → ∀ i < w, let p := a + BitVec.ofNat 64 i
    ((input s).Contains p ∨ (idLoan s).Contains p ∨ (stack s).Contains p) ∧ g.readable p) ∧
  ∀ a, e.write = some a → (actionBytes s).Contains a ∧ g.writable a


end Discv5.EmitFound.X86_64
