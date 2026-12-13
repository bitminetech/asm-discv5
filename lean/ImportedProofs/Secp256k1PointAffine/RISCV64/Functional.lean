import ImportedProofs.Secp256k1PointAffine.RISCV64.Coordinates
import ImportedProofs.Secp256k1PointAffine.RISCV64.Platform

namespace Discv5.Imported.Secp256k1PointAffine.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.HMACSHA256.RISCV64 (frameSlot)

structure AffineResult (s out : CPU) : Prop where
  coordinates : ((readLimbs out.mem (xAddress s)).value, (readLimbs out.mem (yAddress s)).value) =
    affine (xValue s) (yValue s) (zValue s)
  pc : out.pc = s.reg 1
  sp : out.reg 2 = s.reg 2
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  globals : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → out.reg r = s.reg r
  frame : ∀ p, ¬(callStack s).Contains p → ¬(callOutput s).Contains p → out.mem.cells p = s.mem.cells p

structure Sequence (s : CPU) where
  inverted : CPU
  xScaled : CPU
  xDecoded : CPU
  yScaled : CPU
  yDecoded : CPU

noncomputable def Sequence.trace {s : CPU} (states : Sequence s) (c : WrapperEntry s) : List (List Access) :=
  (((((observations (entry ++ [powerCall]) s ++ (powerInvocation c).trace) ++
    ProductSite.xProduct.trace states.inverted) ++ ProductSite.xDecode.trace states.xScaled) ++
    ProductSite.yProduct.trace states.xDecoded) ++ ProductSite.yDecode.trace states.yScaled) ++
    observations leave states.yDecoded

structure Sequence.Pointers {s : CPU} (states : Sequence s) : Prop where
  inverted : states.inverted.pc = s.pc + 0x46#64 ∧ Discv5.Imported.Secp256k1PointAffine.RISCV64.Pointers s states.inverted
  xScaled : states.xScaled.pc = s.pc + 0x52#64 ∧ Discv5.Imported.Secp256k1PointAffine.RISCV64.Pointers s states.xScaled
  xDecoded : states.xDecoded.pc = s.pc + 0x5e#64 ∧ Discv5.Imported.Secp256k1PointAffine.RISCV64.Pointers s states.xDecoded
  yScaled : states.yScaled.pc = s.pc + 0x6e#64 ∧ Discv5.Imported.Secp256k1PointAffine.RISCV64.Pointers s states.yScaled
  yDecoded : states.yDecoded.pc = s.pc + 0x7e#64 ∧ Discv5.Imported.Secp256k1PointAffine.RISCV64.Pointers s states.yDecoded

private theorem initial_active {s t : CPU} (c : WrapperEntry s) (info : PowerReturned s t)
    (first : Replay (familyAt s.pc) (powerEntry s) (powerInvocation c).trace t) : AffineState s t := by
  have entryPath := entry_replay rfl c.image c.exec c.data
  refine ⟨info.pointers, NativeMemory.after c (NativeMemory.initial c) (entryPath.append first),
    Persistent.power c info, ?_, ?_⟩
  · intro r kept
    exact (info.globals r kept).trans (powerEntry_platform s r kept)
  · intro p offStack _
    exact power_outside_original c info p offStack

set_option maxRecDepth 16000 in
theorem functional {s : CPU} (c : WrapperEntry s) :
    ∃ states : Sequence s, states.Pointers ∧
      Replay (familyAt s.pc) s (states.trace c) (finished states.yDecoded) ∧
      AffineResult s (finished states.yDecoded) := by
  obtain ⟨inverse, p, m⟩ := power_effect c
  have active := initial_active c m p
  obtain ⟨xs, pxs, axs, offXs, xScaled⟩ := run_xProduct c active m.pc
  obtain ⟨xd, pxd, axd, offXd, xDecoded⟩ := run_xDecode c axs offXs xScaled
  obtain ⟨ys, pys, ays, offYs, yScaled, xKept₁⟩ := run_yProduct c axd offXd
  obtain ⟨yd, pyd, ayd, offYd, yDecoded, xKept₂⟩ := run_yDecode c ays offYs yScaled
  let states : Sequence s := ⟨inverse, xs, xd, ys, yd⟩
  have flags : states.Pointers :=
    ⟨⟨m.pc, active.pointers⟩, ⟨offXs, axs.pointers⟩, ⟨offXd, axd.pointers⟩,
      ⟨offYs, ays.pointers⟩, ⟨offYd, ayd.pointers⟩⟩
  have ret := leave_replay offYd ayd.memory.image ayd.memory.wrapperExec (return_data ayd.memory ayd.pointers)
  have abi := leave_effect (return_slots c ayd.pointers ayd.values) c.returnAligned
  have full := (((((entry_replay rfl c.image c.exec c.data).append p).append pxs).append pxd).append pys).append pyd
  refine ⟨states, flags, full.append ret, ?_⟩
  refine ⟨?_, abi.pc, abi.sp, abi.registers, ?_, ?_⟩
  · rw [abi.memory, xKept₂, xKept₁, xDecoded, yDecoded]
    rfl
  · intro r kept
    exact (finished_platform yd r kept).trans (ayd.globals r kept)
  · intro a offStack offOutput
    rw [abi.memory]
    exact ayd.frame a offStack offOutput

end Discv5.Imported.Secp256k1PointAffine.RISCV64
