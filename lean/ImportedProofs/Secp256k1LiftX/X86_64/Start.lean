import ImportedProofs.Secp256k1LiftX.X86_64.EntryAccess

namespace Discv5.Imported.Secp256k1LiftX.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64 (byteView byteView_read)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.P256.PointLoad.X86_64 (modulusWordsAt limbs)
open Crypto.Kzg.FrFromDigest (digestWords decodeWord)
open AES128GHASH.RV64 (octets)
open Discv5.Imported.Secp256k1PointAffine.X86_64 (restrictAuthority)

def coordinate (s : Cpu) := digestWords (byteView s.mem) (s.regs.get .rsi + 1#64)

private theorem input_base_mem {s t : Cpu} {a : Authority} {trace} (h : Invocation s a)
    (path : LinkedReplay (family s.rip) (restrictAuthority (scope s) a) s trace t) :
    t.mem.read (s.regs.get .rsi) = tagByte s := by
  apply h.input_unchanged path
  simpa only [inputRegion, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using
    caller_region_contains_offset (inputRegion s) h.input.extent 0 (by change 0 < 33; decide)

theorem Invocation.run_tag {s : Cpu} {a : Authority} (h : Invocation s a) :
    let t := tagged s
    t.rip = s.rip + (if recognizedTag (tagByte s) then 0x36#64 else 0x234#64) ∧
    t.regs.get .r12 = (tagByte s).zeroExtend 64 ∧ BodyContext s t ∧
    LinkedReplay (family s.rip) (restrictAuthority (scope s) a) s (tagTrace s) t := by
  let t := execute enterCode s
  let restricted := h.restrict
  have opened := enter_effect s h.live
  have assembled := restricted.executable .lift
  have image := h.code .lift
  have atBase : Routine.address s.rip .lift = s.rip := BitVec.add_zero _
  rw [atBase] at assembled image
  have code : CodeAuthority instructions s.rip _ := ⟨assembled.code, assembled.separate⟩
  have prefixPath := path_replay_exact wrapper_checks.1 (BitVec.add_zero _).symm image code
    restricted.enter_data opened.live
  have canonicalTarget : canonical (t.rip + 529#64) = true := by
    rw [opened.pc, BitVec.add_assoc]
    exact h.near 0x234 (by change 0x234 < 0x14e8; decide)
  have tag : (t.mem.readSize .b (t.regs.get .rbp)).setWidth 8 = tagByte s := by
    rw [opened.input, byte_size, input_base_mem h prefixPath]
    bv_omega
  obtain ⟨pc, parity, _, stack, _, live⟩ := tag_dispatch t opened.live canonicalTarget
  obtain ⟨input, output, table⟩ := tag_frame_registers t opened.live canonicalTarget
  have tagPath := path_replay_exact wrapper_checks.2.1 opened.pc
    (prefixPath.keeps_code assembled image) code (restricted.tag_data opened.context) live
  refine ⟨?_, ?_, ⟨live, stack.trans opened.stack, output.trans opened.output,
    input.trans opened.input, table.trans opened.modulus⟩, prefixPath.append tagPath⟩
  · unfold tagged
    rw [pc, tag, opened.pc]
    by_cases yes : recognizedTag (tagByte s) <;> simp [yes, BitVec.add_assoc]
  · unfold tagged
    rw [parity, tag]

theorem Invocation.coordinate_same {s t : Cpu} {a : Authority} {trace} (h : Invocation s a)
    (path : LinkedReplay (family s.rip) (restrictAuthority (scope s) a) s trace t)
    (ctx : BodyContext s t) :
    digestWords (byteView t.mem) (t.regs.get .rbp + 1#64) = coordinate s := by
  rw [ctx.input, coordinate, digestWords, digestWords]
  have word (off : Nat) (fit : off + 8 ≤ 33) :
      decodeWord (byteView t.mem) (s.regs.get .rsi + BitVec.ofNat 64 off) =
      decodeWord (byteView s.mem) (s.regs.get .rsi + BitVec.ofNat 64 off) := by
    unfold decodeWord octets
    congr 2
    apply List.map_congr_left
    intro i member
    have hi := List.mem_range.mp member
    simp only [byteView_read, BitVec.add_assoc, ← BitVec.ofNat_add]
    apply congrArg UInt8.ofBitVec
    apply h.input_unchanged path
    exact caller_region_contains_offset (inputRegion s) h.input.extent (off + i)
      (by change off + i < 33; omega)
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [word 25 (by decide), word 17 (by decide), word 9 (by decide), word 1 (by decide)]

end Discv5.Imported.Secp256k1LiftX.X86_64
