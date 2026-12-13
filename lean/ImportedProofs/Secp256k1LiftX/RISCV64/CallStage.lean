import ImportedProofs.Secp256k1LiftX.RISCV64.Children
import ImportedProofs.Secp256k1LiftX.RISCV64.FrameGrants

namespace Discv5.Imported.Secp256k1LiftX.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Invert.RISCV64 (DataGrants observations)
open Crypto.P256.ModPow.RISCV64 (run)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.RISCV64 (readLimbs writeLimbs)
open Crypto.P256.PointLoad.ARM64 (FieldOp fieldValue)
open Crypto.P256.PointLoad.RISCV64 (Operands fieldRead fieldMemory fieldRun fieldCode)

def CallSite.entered (site : CallSite) (s : CPU) : CPU := run site.code s

def CallSite.resume (site : CallSite) (base : Addr) : Addr :=
  base + BitVec.ofNat 64 (site.callOffset + 4)

def CallSite.fieldEvents (site : CallSite) (op : FieldOp) (s : CPU) : List (List Access) :=
  observations site.code s ++ observations (nativeFieldCode op) (site.entered s)

private theorem multiply_parity (s : CPU) (args : Operands .mul s) :
    (fieldRun .mul s).reg 19 = s.reg 19 := by
  open Crypto.P256.ModMul.RISCV64 in
  obtain ⟨regions, modulus⟩ := args.multiply rfl
  open Crypto.P256.ModMul.RISCV64 in
  have inputs : Inputs s := by
    have m := load_limbs_outside s regions.stack (constantRegion s) regions.constants regions.constantsSeparate (by change 32 ≤ 40; decide)
    have b := load_limbs_outside s regions.stack (rightRegion s) regions.right regions.rightSeparate (by change 32 ≤ 32; decide)
    have inv := read_outside_stack s regions.stack (constantRegion s) regions.constants regions.constantsSeparate 32 (by change 40 ≤ 40; decide)
    constructor
    · change Crypto.P256.ModMul.Modulus (readLimbs (savedMemory s) (s.reg 13)).value
        ((savedMemory s).read64 (s.reg 13 + 32#64)).toNat
      exact (congrArg (fun w : Words => Crypto.P256.ModMul.Modulus w.value _) m).mpr
        ((congrArg (fun w : Addr => Crypto.P256.ModMul.Modulus _ w.toNat) inv).mpr modulus)
    · change (readLimbs (savedMemory s) (s.reg 12)).value < (readLimbs (savedMemory s) (s.reg 13)).value
      exact (congrArg₂ (fun x y : Words => x.value < y.value) b m).mpr args.right
  open Crypto.P256.ModMul.RISCV64 in
  obtain ⟨words, serial⟩ := computed_output s inputs
  have lowered (code : List Crypto.Poly1305.RISCV64.Op) (state : CPU) :
      Crypto.P256.ModAdd.RISCV64.execute (code.map Crypto.AES128CTR.RISCV64.Op.core) state =
        Crypto.Poly1305.RISCV64.execute code state := by
    induction code generalizing state with
    | nil => rfl
    | cons i rest ih => exact ih (i.step state)
  change (Crypto.P256.ModAdd.RISCV64.execute (Crypto.P256.ModMul.RISCV64.program.map .core) s).reg 19 = s.reg 19
  rw [lowered]
  exact Crypto.P256.ModMul.RISCV64.restore_saved s _ words regions serial (19, 3) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5500000 in
theorem field_keeps_parity (op : FieldOp) (s : CPU) (args : Operands op s) :
    (fieldRun op s).reg 19 = s.reg 19 := by
  cases op
  · exact multiply_parity s args
  · exact Crypto.AES128CTR.RISCV64.run_keeps_register _ _ _ (fun instruction member bad => by
      have slots : (fieldCode .add).all (fun i => !(i.registerTarget == some 19)) = true := by decide +kernel
      have allowed := List.all_eq_true.mp slots instruction member
      simp [bad] at allowed)
  · exact Crypto.AES128CTR.RISCV64.run_keeps_register _ _ _ (fun instruction member bad => by
      have slots : (fieldCode .sub).all (fun i => !(i.registerTarget == some 19)) = true := by decide +kernel
      have allowed := List.all_eq_true.mp slots instruction member
      simp [bad] at allowed)

structure FieldStage (site : CallSite) (op : FieldOp) (base : Addr) (s t : CPU) (words : Words) : Prop where
  pc : t.pc = site.resume base
  output : t.reg 9 = s.reg 9
  input : t.reg 18 = s.reg 18
  modulus : t.reg 27 = s.reg 27
  parity : t.reg 19 = s.reg 19
  stack : t.reg 2 = s.reg 2
  memory : t.mem = writeLimbs (fieldMemory op (site.entered s)) (site.pointers s).1 words
  value : words.value = fieldValue op (readLimbs s.mem (s.reg 27)).value
    (readLimbs s.mem (site.pointers s).2.1).value (readLimbs s.mem (site.pointers s).2.2).value

theorem CallSite.field_stage (site : CallSite) (op : FieldOp) (kind : site.target = fieldRoutine op)
    {base : Addr} {s : CPU} (pc : s.pc = base + BitVec.ofNat 64 site.startOffset)
    (grants : Grants base s)
    (exec : CodeGrants ((images base).bytes (fieldRoutine op)) ((images base).address (fieldRoutine op)) s)
    (data : DataGrants (nativeFieldCode op) (site.entered s)) (operands : Operands op (site.entered s)) :
    ∃ words, Replay (images base) s (site.fieldEvents op s) (fieldRun op (site.entered s)) ∧
      FieldStage site op base s (fieldRun op (site.entered s)) words := by
  let entry := site.entered s
  have entered : EnteredChild site base s entry := site.enters pc
  have pre := site.replay grants pc
  have location : entry.pc = (images base).address (fieldRoutine op) :=
    entered.pc.trans (congrArg (images base).address kind)
  obtain ⟨words, child, effect⟩ := field_replay op location (pre.keeps_code grants.loaded)
    (pre.keeps_exec exec) data operands
  refine ⟨words, pre.append child, ⟨effect.pc.trans entered.link, effect.output.trans entered.output,
    effect.input.trans entered.input, effect.pool.trans entered.pool,
    (field_keeps_parity op entry operands).trans entered.parity, effect.stack.trans entered.stack, ?_, ?_⟩⟩
  · exact effect.memory.trans (congrArg (fun p => writeLimbs (fieldMemory op entry) p words) entered.destination)
  · simpa only [fieldRead, entered.memory, entered.modulus, entered.left, entered.right] using effect.value

end Discv5.Imported.Secp256k1LiftX.RISCV64
