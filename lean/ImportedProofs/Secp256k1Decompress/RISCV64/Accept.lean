import ImportedProofs.Secp256k1Decompress.RISCV64.PublishPath
import ImportedProofs.Secp256k1Decompress.Publication

namespace Discv5.Imported.Secp256k1Decompress.RISCV64

open Crypto.RISCV64 (CPU Addr Access reg_put)
open Crypto.RISCV64.Linked (Replay)
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.P256.ModPow.RISCV64 (run read_word_of_agreement)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.X25519.Invert.RISCV64 (observations scalar Op)
open Discv5.Imported.Secp256k1PointAffine.RISCV64 (Readable.slice)
open Secp256k1LiftX (liftX ProjectivePoint)
open Secp256k1LiftX.RISCV64 (fetchRegion)
open Discv5.Imported.Secp256k1PointAffine.RISCV64 (codeRegion)

structure Published (s out : CPU) : Prop where
  pc : out.pc = s.pc + 530#64
  sp : out.reg 2 = s.reg 2
  status : out.reg 10 = 0#64
  memory : out.mem =
    writeCoordinate (writeCoordinate s.mem (s.reg 2 + 96#64) (s.reg 18))
      (s.reg 2 + 128#64) (s.reg 18 + 32#64)

private theorem serialize {s out : CPU} {src dst : Nat}
    (p : PublishedCoordinate s out src dst) : out.mem =
      writeCoordinate s.mem (s.reg 2 + BitVec.ofNat 64 src) (s.reg 18 + BitVec.ofNat 64 dst) := by
  rw [p.memory]
  unfold serializedMemory writeCoordinate
  congr 1
  funext i
  simp only [serializedWords, bigEndianWord, BitVec.ofNat_add, BitVec.add_assoc]

theorem publish_effect (s : CPU) : Published s (run publish s) := by
  let a := run (publishCoordinate 96 0) s
  let b := run (publishCoordinate 128 32) a
  have x := publish_coordinate s 96 0
  have y := publish_coordinate a 128 32
  have code : run publish s = (b.advance 2).put 10 0 := by
    simp only [publish, run, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rfl
  rw [code]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change b.pc + 2#64 = _
    rw [show b.pc = _ from y.pc, show a.pc = _ from x.pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · simp only [reg_put, Crypto.RISCV64.reg_advance]
    exact y.stack.trans x.stack
  · simp [reg_put]
  · change b.mem = _
    rw [serialize y, serialize x, show a.reg 2 = _ from x.stack, show a.reg 18 = _ from x.output,
      BitVec.add_zero]

structure Accepted (s out : CPU) (point : ProjectivePoint) : Prop where
  pc : out.pc = s.reg 1
  sp : out.reg 2 = s.reg 2
  registers : ∀ i : Fin 13, out.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  status : out.reg 10 = 0#64
  result : coordinateAt out.mem (destination s).base ++ coordinateAt out.mem ((destination s).base + 32#64) =
    coordinateBytes point.x ++ coordinateBytes point.y
  frame : ∀ p, ¬ (stack s).Contains p → ¬ (destination s).Contains p → out.mem.cells p = s.mem.cells p

def AcceptedTrace (s : CPU) (point : ProjectivePoint) (events : List (List Access)) : Prop :=
  ∃ t trace, AffineReturned s t point ∧ AffineTrace s trace ∧
    events = (trace ++ observations publish t) ++ observations leaveFrame (run publish t)

set_option maxRecDepth 17000 in
set_option maxHeartbeats 8000000 in
theorem Entry.accept {s : CPU} {point : ProjectivePoint} (h : Entry s) (table : LiftTable s)
    (exponent : (readLimbs s.mem (s.pc + 0x2b18#64)).value = Secp256k1PointAffine.inverseExponent)
    (liftExec : ∀ r, s.mem.canExec (fetchRegion (s.pc + 0x1960#64) r).base
      (fetchRegion (s.pc + 0x1960#64) r).bytes = true)
    (affineExec : ∀ r, s.mem.canExec (codeRegion (s.pc + 0x2220#64) r).base
      (codeRegion (s.pc + 0x2220#64) r).bytes = true)
    (valid : liftX (inputTag s) (inputX s) = some point) :
    ∃ out steps, Replay (images s.pc) s steps out ∧ Accepted s out point ∧ steps.length ≤ stepBound ∧ AcceptedTrace s point steps := by
  obtain ⟨t, chronicle, first, ret, count, observed⟩ := h.affine_return table exponent liftExec affineExec valid
  let body := run publish t
  have effect := publish_effect t
  have beforeExit := wrapper_replay (publication_layout s.pc) ret.pc (first.keeps_code h.loaded)
    (first.keeps_exec (h.executable .decompress)) (h.publication_data first ret)
  have history := first.append beforeExit
  have exitPC : body.pc = s.pc + 0x246#64 := by
    rw [show body.pc = _ from effect.pc, ret.pc, BitVec.add_assoc]
    rfl
  have sp : body.reg 2 = s.reg 2 - 272#64 := effect.sp.trans ret.sp
  have offset : t.reg 2 + 128#64 = (stack s).base + BitVec.ofNat 64 640 := by
    change _ = s.reg 2 - 784#64 + _
    rw [ret.sp]
    bv_omega
  have bytes := published_pair t.mem (stack s) (destination s) 640 (t.reg 2 + 96#64)
    rfl h.stackRead.extent h.outputWrite.extent h.stackOutput (by change 640 + 32 ≤ 784; decide)
  obtain ⟨x, y⟩ := Prod.mk.inj ret.coordinates
  change (Crypto.P256.ModAdd.ARM64.readLimbs t.mem (t.reg 2 + 96#64)).value = point.x at x
  change (Crypto.P256.ModAdd.ARM64.readLimbs t.mem (t.reg 2 + 128#64)).value = point.y at y
  rw [offset] at y
  dsimp only at bytes
  rw [x, y] at bytes
  have written : body.mem =
      writeCoordinate (writeCoordinate t.mem (t.reg 2 + 96#64) (destination s).base)
        ((stack s).base + BitVec.ofNat 64 640) ((destination s).base + 32#64) := by
    rw [show body.mem = _ from effect.memory, ret.output, offset]
    rfl
  have restore (i : Fin 13) :
      body.mem.read64 (savedBase s + BitVec.ofNat 64 (8 * i.val)) = s.reg (frameSlot i.val).register := by
    have read := Readable.slice h.stackRead 672 104 (by decide) (by decide : 672 + 104 ≤ 784)
    have word := read_word_of_agreement t.mem body.mem (saveArea s) read.extent
      (fun p hit => by
        rw [written]
        exact bytes.2 p (fun dst => h.stackOutput p ⟨regionSlice_inside _ _ _
          h.stackRead.extent (by change _ ≤ 784; decide) p hit, dst⟩)) (8 * i.val)
      (by change _ ≤ 104; have := i.isLt; omega)
    rw [save_base] at word
    exact word.trans (ret.saved i)
  have final := leave_effect s body sp h.linkEven restore
  have leaving := wrapper_replay (wrapper_paths s.pc).2.2.2.2 exitPC (history.keeps_code h.loaded)
    (history.keeps_exec (h.executable .decompress)) (h.return_grants history sp)
  refine ⟨run leaveFrame body, (chronicle ++ observations publish t) ++ observations leaveFrame body,
    history.append leaving, ⟨final.pc, final.stack, final.restored, final.result.trans effect.status, ?_, ?_⟩, ?_, ⟨t, chronicle, ret, observed, rfl⟩⟩
  · rw [final.memory, written]
    exact bytes.1
  · intro p offStack offOutput
    rw [final.memory, written]
    exact (bytes.2 p offOutput).trans (ret.frame p offStack)
  · rw [List.length_append, List.length_append]
    change chronicle.length + 137 + 15 ≤ stepBound
    unfold stepBound
    omega

end Discv5.Imported.Secp256k1Decompress.RISCV64
