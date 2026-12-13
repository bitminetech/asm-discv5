import ImportedProofs.Secp256k1LiftX.X86_64.Initialize

namespace Discv5.Imported.Secp256k1LiftX.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.P256.PointLoad.X86_64 (loadCoordinate compareModulus coordinate_effect comparison_path rangeCheck)

theorem coordinate_keeps_tag (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 510#64) = true) :
    (execute coordinateCode s).regs.get .r12 = s.regs.get .r12 := by
  let loaded := execute (loadCoordinate 1) s
  have coordinate := coordinate_effect s 1 live
  have canon : canonical (loaded.rip + 38#64 + 0x1bc#64) = true := by
    rw [show loaded.rip = s.rip + 28#64 from coordinate.pc]
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using target
  have checked := comparison_path loaded 0x1bc#64 (coordinate.live.trans live) canon
  unfold coordinateCode rangeCheck
  rw [execute_append]
  exact (checked.other .r12 (by decide)).trans (coordinate.saved .r12 (by decide) (by decide) (by decide) (by decide))

theorem Invocation.initial_tag {s : Cpu} {a : Authority} (h : Invocation s a)
    (tag : recognizedTag (tagByte s)) :
    (initialized s).regs.get .r12 = (tagByte s).zeroExtend 64 := by
  obtain ⟨pc, preserved, ctx, _⟩ := h.run_tag
  rw [if_pos tag] at pc
  have atTarget : canonical ((tagged s).rip + 510#64) = true := by
    rw [pc, BitVec.add_assoc]
    exact h.near 0x234 (by change _ < 0x14e8; decide)
  obtain ⟨_, _, _, _, _, _, _, _, done⟩ := coordinate_dispatch (tagged s) ctx.live atTarget
  have stored := input_store (checked s) done
  exact (congrArg (fun regs : Regs => regs.get .r12) stored.registers).trans
    ((coordinate_keeps_tag (tagged s) ctx.live atTarget).trans preserved)

end Discv5.Imported.Secp256k1LiftX.X86_64
