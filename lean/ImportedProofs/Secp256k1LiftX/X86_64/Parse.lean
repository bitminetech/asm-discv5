import ImportedProofs.Secp256k1LiftX.X86_64.Start
import ImportedProofs.Secp256k1LiftX.X86_64.ImageValues

namespace Discv5.Imported.Secp256k1LiftX.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.P256.PointLoad.X86_64 (modulusWordsAt limbs)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Discv5.Imported.Secp256k1PointAffine.X86_64 (restrictAuthority)

theorem Invocation.run_coordinate {s : Cpu} {a : Authority} (h : Invocation s a)
    (tag : recognizedTag (tagByte s)) :
    let t := checked s
    t.rip = s.rip + (if (coordinate s).value < prime then 0x78#64 else 0x234#64) ∧
    limbs t = coordinate s ∧ t.regs.get .rax = 5#64 ∧ BodyContext s t ∧
    LinkedReplay (family s.rip) (restrictAuthority (scope s) a) s (coordinateTrace s) t := by
  let restricted := h.restrict
  obtain ⟨entered, _, ctx, path⟩ := h.run_tag
  rw [if_pos tag] at entered
  have canon : canonical ((tagged s).rip + 510#64) = true := by
    rw [entered, BitVec.add_assoc]
    exact h.near 0x234 (by change 0x234 < 0x14e8; decide)
  have compared : (modulusWordsAt (tagged s)).value = prime := by
    change (readLimbs (tagged s).mem ((tagged s).regs.get .r15)).value = prime
    rw [ctx.table]
    have same := h.image_limbs path (off := 0x1358) (by decide)
    change (readLimbs (tagged s).mem (s.rip + 0x1358#64)).value = prime
    rw [same]
    exact h.modulus
  obtain ⟨branch, decoded, _, status, stack, table, input, output, live⟩ :=
    coordinate_dispatch (tagged s) ctx.live canon
  have data := restricted.coordinate_data ctx
  have executable := restricted.executable .lift
  have image := path.keeps_code executable (h.code .lift)
  have base : Routine.address s.rip .lift = s.rip := BitVec.add_zero _
  rw [base] at executable image
  have code : CodeAuthority instructions s.rip _ := ⟨executable.code, executable.separate⟩
  have parsing := path_replay_exact wrapper_checks.2.2.1 entered image code data live
  have coordinateEq := h.coordinate_same path ctx
  refine ⟨?_, decoded.trans coordinateEq, status,
    ⟨live, stack.trans ctx.stack, output.trans ctx.output, input.trans ctx.input, table.trans ctx.table⟩,
    path.append parsing⟩
  unfold checked
  rw [branch, coordinateEq, compared, entered]
  split <;> rw [BitVec.add_assoc] <;> rfl

end Discv5.Imported.Secp256k1LiftX.X86_64
