import ImportedProofs.Secp256k1LiftX.X86_64.Linked
import Proofs.P256PointLoad.X86FieldEffect

namespace Discv5.Imported.Secp256k1LiftX.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.LocalReplay (Replay DataGrants loaded fragment_replay)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.P256.PointLoad.ARM64 (FieldOp)
open Crypto.P256.PointLoad.X86_64
  (FieldEffect LeafOperands MulFootprints fieldCode fieldRun fieldRead leafTrace field_checked
    mul_field_effect add_field_effect sub_field_effect)

def fieldRoutine : FieldOp → Routine
  | .mul => .multiply
  | .add => .add
  | .sub => .subtract

private theorem lift_field {base : Val} {op : FieldOp} {a : Authority} {s t : Cpu} {code events}
    (replay : Replay (Routine.bytes (fieldRoutine op)) (Routine.address base (fieldRoutine op)) a s code events t) :
    LinkedReplay (family base) a s events t := by
  induction replay with
  | nil => exact .nil _
  | @step before after i rest trace data live fetched form observed allowed _ ih =>
    cases op
    · exact LinkedReplay.step (family := family base) (r := Routine.multiply) live fetched form observed allowed ih
    · exact LinkedReplay.step (family := family base) (r := Routine.add) live fetched (.field form) observed allowed ih
    · exact LinkedReplay.step (family := family base) (r := Routine.subtract) live fetched (.field form) observed allowed ih

theorem field_replay {base : Val} {s : Cpu} {a : Authority} (op : FieldOp)
    (pc : s.rip = (family base).address (fieldRoutine op))
    (image : loaded ((family base).bytes (fieldRoutine op)) ((family base).address (fieldRoutine op)) s)
    (code : CodeAuthority ((family base).bytes (fieldRoutine op)) ((family base).address (fieldRoutine op)) a)
    (data : DataGrants a (fieldCode op) s) (live : (fieldRun op s).ms = none) :
    LinkedReplay (family base) a s (leafTrace op s) (fieldRun op s) := by
  have checked : Crypto.X86_64.LocalReplay.checkFragment (Routine.bytes (fieldRoutine op)) 0 (fieldCode op) = true := by
    cases op
    · exact field_checked .mul
    · exact field_checked .add
    · exact field_checked .sub
  have located : s.rip = Routine.address base (fieldRoutine op) + BitVec.ofNat 64 0 := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using pc
  obtain ⟨events, path⟩ := fragment_replay checked located image code data live
  unfold leafTrace
  rw [← path.observes]
  exact lift_field path

theorem mul_replay {base : Val} {s : Cpu} {a : Authority}
    (pc : s.rip = (family base).address .multiply)
    (image : loaded ((family base).bytes .multiply) ((family base).address .multiply) s)
    (code : CodeAuthority ((family base).bytes .multiply) ((family base).address .multiply) a)
    (data : DataGrants a (fieldCode .mul) s) (frame : MulFootprints s) (live : s.ms = none)
    (returns : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (table : Crypto.P256.ModMul.Modulus (fieldRead s .rcx).value (s.mem.readSize .q (s.regs.get .rcx + 32#64)).toNat)
    (right : (fieldRead s .rdx).value < (fieldRead s .rcx).value) :
    ∃ words, LinkedReplay (family base) a s (leafTrace .mul s) (fieldRun .mul s) ∧
      FieldEffect .mul s (fieldRun .mul s) words := by
  obtain ⟨words, effect⟩ := mul_field_effect s frame live returns table right
  exact ⟨words, field_replay .mul pc image code data effect.live, effect⟩

theorem add_replay {base : Val} {s : Cpu} {a : Authority}
    (pc : s.rip = (family base).address .add)
    (image : loaded ((family base).bytes .add) ((family base).address .add) s)
    (code : CodeAuthority ((family base).bytes .add) ((family base).address .add) a)
    (data : DataGrants a (fieldCode .add) s) (operands : LeafOperands s) :
    ∃ words, LinkedReplay (family base) a s (leafTrace .add s) (fieldRun .add s) ∧
      FieldEffect .add s (fieldRun .add s) words := by
  obtain ⟨words, effect⟩ := add_field_effect s operands
  exact ⟨words, field_replay .add pc image code data effect.live, effect⟩

theorem sub_replay {base : Val} {s : Cpu} {a : Authority}
    (pc : s.rip = (family base).address .subtract)
    (image : loaded ((family base).bytes .subtract) ((family base).address .subtract) s)
    (code : CodeAuthority ((family base).bytes .subtract) ((family base).address .subtract) a)
    (data : DataGrants a (fieldCode .sub) s) (operands : LeafOperands s) :
    ∃ words, LinkedReplay (family base) a s (leafTrace .sub s) (fieldRun .sub s) ∧
      FieldEffect .sub s (fieldRun .sub s) words := by
  obtain ⟨words, effect⟩ := sub_field_effect s operands
  exact ⟨words, field_replay .sub pc image code data effect.live, effect⟩

theorem CallSite.replay (site : CallSite) {base : Val} {s : Cpu} {a : Authority}
    (live : s.ms = none)
    (decoded : Crypto.X86_64.FieldReplay.fetch decodeChunk instructions ((family base).address .lift) s = some site.op)
    (allowed : PermittedAccesses a s site.op [⟨true, s.regs.get .rsp - 8#64, 8⟩]) :
    LinkedReplay (family base) a s [(s.rip, site.op, [⟨true, s.regs.get .rsp - 8#64, 8⟩])] (step site.op s) :=
  LinkedReplay.step (family := family base) (r := .lift) live decoded (.call _) rfl allowed (.nil _)

end Discv5.Imported.Secp256k1LiftX.X86_64
