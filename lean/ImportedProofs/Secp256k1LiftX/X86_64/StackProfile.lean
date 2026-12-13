import ImportedProofs.Secp256k1LiftX.X86_64.Requirements
import ImportedProofs.Secp256k1LiftX.X86_64.StackEffect

namespace Discv5.Imported.Secp256k1LiftX.X86_64

open X86
open Crypto.P256.PointLoad.ARM64 (FieldOp)
open Crypto.P256.PointLoad.X86_64 (fieldCode leafTrace parentTrace)
open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.X86_64 (Event)

def stackProfile (start : Nat) (events : List Event) (stop : Nat) : Prop :=
  stackRun start (events.map fun event => event.2.1) = some stop

theorem stackProfile.append {n mid stop : Nat} {front back : List Event}
    (p : stackProfile n front mid) (q : stackProfile mid back stop) :
    stackProfile n (front ++ back) stop := by
  unfold stackProfile at *
  rw [List.map_append]
  exact stack_append p q

private theorem parent_ops (ops : List Instr) (s : Cpu) :
    (parentTrace ops s).map (fun e => e.2.1) = ops := by
  induction ops generalizing s with
  | nil => rfl
  | cons i rest ih => simp only [parentTrace, List.map_cons, ih]

private theorem public_ops (ops : List Instr) (s : Cpu) :
    (publicEvents ops s).map (fun e => e.2.1) = ops := by
  induction ops generalizing s with
  | nil => rfl
  | cons i rest ih => simp only [publicEvents, List.map_cons, ih]

private theorem leaf_ops (ops : List Instr) (s : Cpu) :
    (Crypto.X86_64.LocalReplay.observe ops s).map (fun e => e.2.1) = ops := by
  induction ops generalizing s with
  | nil => rfl
  | cons i rest ih => simp only [Crypto.X86_64.LocalReplay.observe, Crypto.Kzg.FrMul.X86_64.observe, List.map_cons, ih]

private theorem mul_ops (ops : List Instr) (s : Cpu) :
    (Crypto.P256.ModMul.X86_64.observe ops s).map (fun e => e.2.1) = ops := by
  induction ops generalizing s with
  | nil => rfl
  | cons i rest ih => simp only [Crypto.P256.ModMul.X86_64.observe,
      Crypto.Kzg.FrMul.X86_64.observe, List.map_cons, ih]

theorem parent_profile {n m : Nat} {ops : List Instr} (h : stackRun n ops = some m)
    (s : Cpu) : stackProfile n (parentTrace ops s) m := by
  unfold stackProfile
  rwa [parent_ops]

private theorem public_profile {n m : Nat} {ops : List Instr} (h : stackRun n ops = some m)
    (s : Cpu) : stackProfile n (publicEvents ops s) m := by
  unfold stackProfile
  rwa [public_ops]

theorem enter_profile (site : CallSite) (s : Cpu) : stackProfile 256 (site.enterTrace s) 264 := by
  unfold stackProfile CallSite.enterTrace
  simp only [List.map_append, parent_ops, List.map_cons, List.map_nil]
  cases site <;> decide +kernel

theorem field_profile (site : CallSite) (s : Cpu) : stackProfile 256 (site.fieldTrace s) 256 := by
  apply (enter_profile site s).append
  unfold stackProfile leafTrace
  rw [leaf_ops]
  generalize site.fieldOp = field
  cases field <;> decide +kernel

namespace PowerProfile

open Crypto.P256.ModPow.X86_64

theorem product_profile (site : ProductSite) (s : Cpu) : stackProfile 384 (site.trace s) 384 := by
  unfold stackProfile ProductSite.trace
  simp only [List.map_append, public_ops, List.map_cons, List.map_nil, mul_ops]
  cases site <;> decide +kernel

theorem cycle_profile (s : Cpu) : stackProfile 384 (cycleTrace s) 384 := by
  unfold cycleTrace productTrace
  dsimp only
  refine stackProfile.append (mid := 384) (stackProfile.append
    ((product_profile .square s).append (public_profile (m := 384) (by decide +kernel) _)) ?_) ?_
  · split
    · exact product_profile .multiply _
    · rfl
  · exact public_profile (by decide +kernel) _

attribute [local irreducible] cycle cycleTrace in
theorem loop_profile (n : Nat) (s : Cpu) : stackProfile 384 (loopTrace n s) 384 := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [loopTrace]
    exact (cycle_profile s).append (ih _)

theorem invocation_profile {base : Val} (c : Crypto.P256.ModPow.X86_64.Invocation base) :
    stackProfile 264 c.trace 256 := by
  unfold Crypto.P256.ModPow.X86_64.Invocation.trace
  exact ((public_profile (by decide +kernel) _).append (loop_profile _ _)).append
    (public_profile (by decide +kernel) _)

end PowerProfile

theorem tag_profile (s : Cpu) : stackProfile 8 (tagTrace s) 256 := by
  exact (parent_profile (m := 256) (by decide +kernel) s).append (parent_profile (by decide +kernel) _)

theorem coordinate_profile (s : Cpu) : stackProfile 8 (coordinateTrace s) 256 :=
  (tag_profile s).append (parent_profile (by decide +kernel) _)

theorem initial_profile (s : Cpu) : stackProfile 8 (initialTrace s) 256 :=
  (coordinate_profile s).append (parent_profile (by decide +kernel) _)

theorem leave_profile (s : Cpu) : stackProfile 256 (parentTrace leaveCode s) 0 :=
  parent_profile (by decide +kernel) s

theorem radicand_profile (s : Cpu) : stackProfile 8 (radicandTrace s) 256 :=
  ((((initial_profile s).append (field_profile .encode _)).append (field_profile .squareX _)).append
    (field_profile .cube _)).append (field_profile .radicand _)

theorem root_profile {s : Cpu} {a : Crypto.Baseline.Authority} (c : SquarePower s a) :
    stackProfile 8 (rootTrace c) 256 :=
  ((radicand_profile s).append ((enter_profile .candidate _).append
    (PowerProfile.invocation_profile c.invocation))).append (field_profile .squareY _)

theorem comparison_profile (s : Cpu) : stackProfile 256 (parentTrace squareCode s) 256 :=
  parent_profile (by decide +kernel) s

theorem decoded_profile {s : Cpu} {a : Crypto.Baseline.Authority} (c : SquarePower s a) (before : Cpu) :
    stackProfile 8 (decodedTrace c before) 256 :=
  ((((root_profile c).append (comparison_profile before)).append
    (parent_profile (by decide +kernel) _)).append (field_profile .decode _))

theorem selected_profile {s : Cpu} {a : Crypto.Baseline.Authority} (c : SquarePower s a)
    (before decoded : Cpu) : stackProfile 8 (selectedTrace c before decoded) 256 := by
  unfold selectedTrace
  split
  · exact (decoded_profile c before).append (parent_profile (m := 256) (by decide +kernel) _)
  · exact (((decoded_profile c before).append (parent_profile (m := 256) (by decide +kernel) _)).append
      (parent_profile (by decide +kernel) _)).append (field_profile .negate _)

end Discv5.Imported.Secp256k1LiftX.X86_64
