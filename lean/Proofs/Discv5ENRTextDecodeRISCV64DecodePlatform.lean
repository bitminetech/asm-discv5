import Proofs.Discv5ENRTextDecodeRISCV64ValidatePlatform
import Proofs.Discv5ENRTextDecodeRISCV64DecodedSextet
import Proofs.Discv5ENRTextDecodeRISCV64DecodeInput

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement)

private theorem decode_target_even {base : Address} (aligned : base.toNat % 4 = 0)
    (kind : AlphabetRange) : Sail.BitVec.access (base + kind.decodeTarget) 0 = 0#1 := by
  cases kind
  · exact even_code_target aligned 278 (by decide)
  · exact even_code_target aligned 270 (by decide)
  · exact even_code_target aligned 274 (by decide)

theorem decode_range_from_platform {p : Placement} {s t : Machine} {base input output : Address}
    {byte : BitVec 8} (platform : LinuxPlatform p s base input output) (frame : RamFrame p s t output)
    (kind : AlphabetRange) (pc : t.regs.get? .PC = some (sitePC base kind.decodeSites.1))
    (source : GPR.x6.get t = some (byte.zeroExtend 64))
    (limit : GPR.x28.get t = some (BitVec.ofNat 64 kind.width)) :
    DecodeRangeGrant kind p t base byte := by
  let imm := -(BitVec.ofNat 12 kind.origin)
  let current := sitePC base kind.decodeSites.1 + BitVec.ofNat 64 (siteAt kind.decodeSites.1).encoding.width
  let fall := sitePC base kind.decodeSites.2 + BitVec.ofNat 64 (siteAt kind.decodeSites.2).encoding.width
  have after : RamFrame p s (afterRangeSub t base kind.decodeSites.1 .x7 byte imm) output :=
    frame.writeLinear .x7 (byte.zeroExtend 64 + imm.signExtend 64) current rfl
  exact ⟨⟨platform.execution frame,pc⟩,source,limit,platform.execution after,
    decode_target_even platform.entryAlignment kind,(platform.profile _ (after.writeRegister .nextPC fall rfl)).1⟩

private theorem decode_range_frame {p : Placement} {s t : Machine} {base output : Address}
    (frame : RamFrame p s t output) (kind : AlphabetRange) (byte : BitVec 8) :
    RamFrame p s (kind.decodeState t base byte) output := ram_range_frame frame _ _ .x7 rfl _ _ _ _ _

private theorem symbol_frames {p : Placement} {s t : Machine} {base output : Address}
    (frame : RamFrame p s t output) (byte : BitVec 8) :
    RamFrame p s (symbolDashValue t base) output ∧
    RamFrame p s (symbolDashLiteral t base) output ∧
    RamFrame p s (symbolBranch t base byte) output ∧
    RamFrame p s (symbolUnderscoreValue t base byte) output := by
  have a : RamFrame p s (symbolDashValue t base) output := frame.writeLinear .x7 62 (base+256#64) rfl
  have b : RamFrame p s (symbolDashLiteral t base) output := a.writeLinear .x17 45 (base+260#64) rfl
  have c : RamFrame p s (symbolBranch t base byte) output := ram_equal_frame b 84 byte (45#8) (18#13)
  exact ⟨a,b,c,c.writeLinear .x7 63 (base+268#64) rfl⟩

theorem decode_symbol_from_platform {p : Placement} {s t : Machine} {base input output : Address} {byte : BitVec 8}
    (platform : LinuxPlatform p s base input output) (frame : RamFrame p s t output)
    (pc : t.regs.get? .PC = some (base+252#64)) (source : GPR.x6.get t = some (byte.zeroExtend 64)) :
    DecodeSymbolGrant p t base byte := by
  obtain ⟨a,b,c,d⟩ := symbol_frames (base:=base) frame byte
  exact ⟨⟨platform.execution frame,pc⟩,source,platform.execution a,platform.execution b,
    even_code_target platform.entryAlignment 278 (by decide),
    (platform.profile _ (b.writeRegister .nextPC (base+264#64) rfl)).1,
    fun _ => platform.execution c,fun _ => platform.execution d,
    fun _ => (platform.profile _ (d.writeRegister .nextPC (base+270#64) rfl)).1⟩

theorem sextet_from_platform {p : Placement} {s t : Machine} {base input output : Address} {byte : BitVec 8}
    (platform : LinuxPlatform p s base input output) (frame : RamFrame p s t output)
    (pc : t.regs.get? .PC = some (base+226#64)) (source : GPR.x6.get t = some (byte.zeroExtend 64))
    (limit : GPR.x28.get t = some (26#64)) :
    SextetGrant p t base byte := by
  let a := decodeUpper t base byte
  let b := decodeLower t base byte
  let c := decodeDigitLimit t base byte
  let d := decodeDigit t base byte
  have fa : RamFrame p s a output := decode_range_frame frame .upper byte
  have fb : RamFrame p s b output := decode_range_frame fa .lower byte
  have fc : RamFrame p s c output := fb.writeLinear .x28 10 (base+244#64) rfl
  have fd : RamFrame p s d output := decode_range_frame fc .digit byte
  have adjust : RamFrame p s (lowerAdjusted b base (BitVec.ofNat 64 (byte.toNat-97))) output :=
    fb.writeLinear .x7 (BitVec.ofNat 64 (byte.toNat-97)+26#64) (base+272#64) rfl
  have aByte : GPR.x6.get a = some (byte.zeroExtend 64) :=
    (range_preserves _ _ _ _ _ _ _ (by decide : GPR.x6 ≠ .x7)).trans source
  have bByte : GPR.x6.get b = some (byte.zeroExtend 64) :=
    (range_preserves _ _ _ _ _ _ _ (by decide : GPR.x6 ≠ .x7)).trans aByte
  have cByte : GPR.x6.get c = some (byte.zeroExtend 64) :=
    (linear_get_other _ _ _ _ _ (by decide)).trans bByte
  have dByte : GPR.x6.get d = some (byte.zeroExtend 64) :=
    (range_preserves _ _ _ _ _ _ _ (by decide : GPR.x6 ≠ .x7)).trans cByte
  have aLimit : GPR.x28.get a = some (26#64) :=
    (range_preserves _ _ _ _ _ _ _ (by decide : GPR.x28 ≠ .x7)).trans limit
  have digitLimit : GPR.x28.get c = some (10#64) := linear_get_same _ _ _ _ (by decide)
  refine ⟨decode_range_from_platform platform frame .upper pc source limit,?_,
    fun _ _ => platform.execution fb,fun _ _ => platform.execution adjust,
    fun _ _ => (platform.profile _ (adjust.writeRegister .nextPC (base+274#64) rfl)).1,
    even_code_target platform.entryAlignment 278 (by decide),fun _ _ => platform.execution fb,?_,
    fun _ _ _ => platform.execution fd,?_⟩
  · intro miss
    have aPC := decode_range_pc .upper t base byte
    rw [if_neg miss] at aPC
    exact decode_range_from_platform platform fa .lower aPC aByte aLimit
  · intro _ _
    exact decode_range_from_platform platform fc .digit (read_put _ _ _) cByte digitLimit
  · intro _ _ miss
    have dPC := decode_range_pc .digit c base byte
    rw [if_neg miss] at dPC
    exact decode_symbol_from_platform platform fd dPC dByte

theorem sextet_frame {p : Placement} {s t : Machine} {base output : Address}
    (frame : RamFrame p s t output) (byte : BitVec 8) :
    RamFrame p s (sextetState t base byte) output := by
  have a : RamFrame p s (decodeUpper t base byte) output := decode_range_frame frame .upper byte
  have b : RamFrame p s (decodeLower t base byte) output := decode_range_frame a .lower byte
  have c : RamFrame p s (decodeDigitLimit t base byte) output := b.writeLinear .x28 10 (base+244#64) rfl
  have d : RamFrame p s (decodeDigit t base byte) output := decode_range_frame c .digit byte
  unfold sextetState
  split
  · exact a
  split
  · let value := BitVec.ofNat 64 (byte.toNat-97) + 26#64
    have head := b.writeLinear .x7 value (base+272#64) rfl
    exact ((head.writeRegister .nextPC (base+274#64) rfl).writeRegister .nextPC (base+278#64) rfl).writeRegister .PC (base+278#64) rfl
  split
  · exact d.writeLinear .x7 (BitVec.ofNat 64 (byte.toNat-48) + 52#64) (base+278#64) rfl
  · obtain ⟨_,_,branch,underscore⟩ := symbol_frames (base:=base) d byte
    unfold symbolDone
    split
    · exact branch
    · exact ((underscore.writeRegister .nextPC (base+270#64) rfl).writeRegister .nextPC (base+278#64) rfl).writeRegister .PC (base+278#64) rfl

private theorem decode_range_keeps (kind : AlphabetRange) (s : Machine) (base : Address) (b : BitVec 8)
    (r : GPR) (scratch : r ≠ .x7) :
    r.get (kind.decodeState s base b) = r.get s :=
  range_preserves _ _ _ _ _ _ _ scratch

private theorem symbol_keeps (s : Machine) (base : Address) (b : BitVec 8)
    (r : GPR) (r7 : r ≠ .x7) (r17 : r ≠ .x17) :
    r.get (symbolDone s base b) = r.get s := by
  have a : r.get (symbolDashValue s base) = r.get s := linear_get_other s .x7 r 62 (base+256#64) r7
  have b2 : r.get (symbolDashLiteral s base) = r.get s :=
    (linear_get_other (symbolDashValue s base) .x17 r 45 (base+260#64) r17).trans a
  have c : r.get (symbolBranch s base b) = r.get s := (equal_keeps _ _ _ _ _).trans b2
  have d : r.get (symbolUnderscoreValue s base b) = r.get s :=
    (linear_get_other (symbolBranch s base b) .x7 r 63 (base+268#64) r7).trans c
  unfold symbolDone
  split
  · exact c
  · simpa only [GPR.get_pc,GPR.get_next] using d

theorem sextet_keeps (s : Machine) (base : Address) (b : BitVec 8) (r : GPR)
    (r7 : r ≠ .x7) (r17 : r ≠ .x17) (r28 : r ≠ .x28) :
    r.get (sextetState s base b) = r.get s := by
  have a : r.get (decodeUpper s base b) = r.get s := decode_range_keeps .upper s base b r r7
  have b2 : r.get (decodeLower s base b) = r.get s :=
    (decode_range_keeps .lower (decodeUpper s base b) base b r r7).trans a
  have c : r.get (decodeDigitLimit s base b) = r.get s :=
    (linear_get_other (decodeLower s base b) .x28 r 10 (base+244#64) r28).trans b2
  have d : r.get (decodeDigit s base b) = r.get s :=
    (decode_range_keeps .digit (decodeDigitLimit s base b) base b r r7).trans c
  unfold sextetState
  split
  · exact a
  split
  · have adj : r.get (lowerAdjusted (decodeLower s base b) base (BitVec.ofNat 64 (b.toNat-97))) = r.get s :=
      (linear_get_other (decodeLower s base b) .x7 r _ _ r7).trans b2
    simpa only [lowerFinished,GPR.get_next,GPR.get_pc] using adj
  split
  · exact (linear_get_other (decodeDigit s base b) .x7 r _ _ r7).trans d
  · exact (symbol_keeps (decodeDigit s base b) base b r r7 r17).trans d

end Discv5.ENRTextDecode.RISCV64
