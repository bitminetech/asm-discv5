import Proofs.Discv5ENRTextDecodeRISCV64FrontPlatform

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement)

theorem ram_range_frame {p : Placement} {s t : Machine} {base output : Address}
    (f : RamFrame p s t output) (i br : Fin 121) (scratch : GPR) (h : changedGPR scratch = true)
    (byte : BitVec 8) (imm : BitVec 12) (disp : BitVec 13) (origin width : Nat) :
    RamFrame p s (afterRangeTest t base i br scratch byte imm disp origin width) output := by
  let fall := sitePC base br + BitVec.ofNat 64 (siteAt br).encoding.width
  let target := sitePC base br + disp.signExtend 64
  have sub : RamFrame p s (afterRangeSub t base i scratch byte imm) output :=
    f.writeLinear scratch (byte.zeroExtend 64 + imm.signExtend 64)
      (sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width) h
  exact sub.branch fall target (origin ≤ byte.toNat ∧ byte.toNat < origin+width)

theorem ram_equal_frame {p : Placement} {s t : Machine} {base output : Address}
    (f : RamFrame p s t output) (br : Fin 121) (byte literal : BitVec 8) (disp : BitVec 13) :
    RamFrame p s (afterEqualTest t base br byte literal disp) output :=
  f.branch (sitePC base br + BitVec.ofNat 64 (siteAt br).encoding.width)
    (sitePC base br + disp.signExtend 64) (byte = literal)

theorem validate_range_from_platform {p : Placement} {s t : Machine} {base input output : Address}
    {byte : BitVec 8} (platform : LinuxPlatform p s base input output) (frame : RamFrame p s t output)
    (kind : AlphabetRange) (atPC : t.regs.get? .PC = some (sitePC base kind.sites.1))
    (src : GPR.x7.get t = some (byte.zeroExtend 64)) (threshold : GPR.x29.get t = some (BitVec.ofNat 64 kind.width)) :
    ValidateRangeGrant kind p t base byte := by
  let imm := -(BitVec.ofNat 12 kind.origin)
  let pc := sitePC base kind.sites.1 + BitVec.ofNat 64 (siteAt kind.sites.1).encoding.width
  let fall := sitePC base kind.sites.2 + BitVec.ofNat 64 (siteAt kind.sites.2).encoding.width
  have sub : RamFrame p s (afterRangeSub t base kind.sites.1 .x28 byte imm) output :=
    frame.writeLinear .x28 (byte.zeroExtend 64 + imm.signExtend 64) pc rfl
  exact ⟨⟨platform.execution frame,atPC⟩,src,threshold,platform.execution sub,
    even_code_target platform.entryAlignment 114 (by decide),
    (platform.profile _ (sub.writeRegister .nextPC fall rfl)).1⟩

private theorem range_frame {p : Placement} {s t : Machine} {base output : Address}
    (f : RamFrame p s t output) (kind : AlphabetRange) (byte : BitVec 8) :
    RamFrame p s (kind.after t base byte) output :=
  ram_range_frame f _ _ .x28 rfl _ _ _ _ _

theorem validate_symbol_from_platform {p : Placement} {s t : Machine} {base input output : Address}
    {byte : BitVec 8} (platform : LinuxPlatform p s base input output) (frame : RamFrame p s t output)
    (underscore : Bool) (atPC : t.regs.get? .PC = some (sitePC base (symbolSite underscore)))
    (src : GPR.x7.get t = some (byte.zeroExtend 64))
    (literal : GPR.x17.get t = some ((symbolByte underscore).zeroExtend 64)) :
    ValidateSymbolGrant underscore p t base byte := by
  let br := symbolSite underscore
  let fall := sitePC base br + BitVec.ofNat 64 (siteAt br).encoding.width
  exact ⟨⟨platform.execution frame,atPC⟩,src,literal,even_code_target platform.entryAlignment 114 (by decide),
    (platform.profile _ (frame.writeRegister .nextPC fall rfl)).1⟩

private theorem constant_frame {p : Placement} {s t : Machine} {base output : Address}
    (frame : RamFrame p s t output) (kind : ValidationConstant) :
    RamFrame p s (kind.state t base) output :=
  frame.writeLinear kind.destination _ _ (by cases kind <;> rfl)

private def constantTarget : ValidationConstant → Address
  | .upperLimit => 130
  | .digitLimit => 148
  | .dash => 160
  | .underscore => 168

private theorem constant_pc (kind : ValidationConstant) (s : Machine) (base : Address) :
    (kind.state s base).regs.get? .PC = some (base + constantTarget kind) := by
  have pos : (kind.state s base).regs.get? .PC = some (kind.next base) := read_put _ _ _
  rw [pos]
  cases kind <;> change some ((base+_) + _) = some (base+_) <;> rw [BitVec.add_assoc] <;> rfl

theorem classifier_from_platform {p : Placement} {s t : Machine} {base input output : Address}
    {byte : BitVec 8} (platform : LinuxPlatform p s base input output) (frame : RamFrame p s t output)
    (startPC : t.regs.get? .PC = some (base+128#64)) (loaded : GPR.x7.get t = some (byte.zeroExtend 64)) :
    ClassifierGrant p t base byte := by
  let a := beforeUpper t base
  let b := afterUpper t base byte
  let c := afterLower t base byte
  let d := beforeDigit t base byte
  let e := afterDigit t base byte
  let f := beforeDash t base byte
  let g := afterDash t base byte
  let h := beforeUnderscore t base byte
  let j := afterUnderscore t base byte
  have fa : RamFrame p s a output := constant_frame frame .upperLimit
  have fb : RamFrame p s b output := range_frame fa .upper byte
  have fc : RamFrame p s c output := range_frame fb .lower byte
  have fd : RamFrame p s d output := constant_frame fc .digitLimit
  have fe : RamFrame p s e output := range_frame fd .digit byte
  have ff : RamFrame p s f output := constant_frame fe .dash
  have fg : RamFrame p s g output := ram_equal_frame ff (symbolSite false) byte (symbolByte false) (symbolDisp false)
  have fh : RamFrame p s h output := constant_frame fg .underscore
  have fj : RamFrame p s j output := ram_equal_frame fh (symbolSite true) byte (symbolByte true) (symbolDisp true)
  have aByte : GPR.x7.get a = some (byte.zeroExtend 64) :=
    (linear_get_other _ _ _ _ _ (by decide)).trans loaded
  have bByte : GPR.x7.get b = some (byte.zeroExtend 64) :=
    (range_preserves _ _ _ _ _ _ _ (by decide : GPR.x7 ≠ .x28)).trans aByte
  have cByte : GPR.x7.get c = some (byte.zeroExtend 64) :=
    (range_preserves _ _ _ _ _ _ _ (by decide : GPR.x7 ≠ .x28)).trans bByte
  have dByte : GPR.x7.get d = some (byte.zeroExtend 64) :=
    (linear_get_other _ _ _ _ _ (by decide)).trans cByte
  have eByte : GPR.x7.get e = some (byte.zeroExtend 64) :=
    (range_preserves _ _ _ _ _ _ _ (by decide : GPR.x7 ≠ .x28)).trans dByte
  have fByte : GPR.x7.get f = some (byte.zeroExtend 64) :=
    (linear_get_other _ _ _ _ _ (by decide)).trans eByte
  have gByte : GPR.x7.get g = some (byte.zeroExtend 64) :=
    (equal_keeps _ _ _ _ _).trans fByte
  have hByte : GPR.x7.get h = some (byte.zeroExtend 64) :=
    (linear_get_other _ _ _ _ _ (by decide)).trans gByte
  have aLimit : GPR.x29.get a = some (26#64) := linear_get_same _ _ _ _ (by decide)
  have bLimit : GPR.x29.get b = some (26#64) :=
    (range_preserves _ _ _ _ _ _ _ (by decide : GPR.x29 ≠ .x28)).trans aLimit
  have dLimit : GPR.x29.get d = some (10#64) := linear_get_same _ _ _ _ (by decide)
  have fLit : GPR.x17.get f = some ((symbolByte false).zeroExtend 64) := linear_get_same _ _ _ _ (by decide)
  have hLit : GPR.x17.get h = some ((symbolByte true).zeroExtend 64) := linear_get_same _ _ _ _ (by decide)
  refine ⟨⟨platform.execution frame,startPC⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    even_code_target platform.entryAlignment 326 (by decide),
    (platform.profile _ (fj.writeRegister .nextPC (base+174#64) rfl)).1⟩
  · exact validate_range_from_platform platform fa .upper (constant_pc .upperLimit t base) aByte aLimit
  · intro miss
    exact validate_range_from_platform platform fb .lower (validate_range_fall .upper miss) bByte bLimit
  · intro _ miss
    exact ⟨platform.execution fc,validate_range_fall .lower miss⟩
  · intro _ _
    exact validate_range_from_platform platform fd .digit (constant_pc .digitLimit c base) dByte dLimit
  · intro _ _ miss
    exact ⟨platform.execution fe,validate_range_fall .digit miss⟩
  · intro _ _ _
    exact validate_symbol_from_platform platform ff false (constant_pc .dash e base) fByte fLit
  · intro _ _ _ miss
    exact ⟨platform.execution fg,validate_symbol_fall false miss⟩
  · intro _ _ _ _
    exact validate_symbol_from_platform platform fh true (constant_pc .underscore g base) hByte hLit
  · intro _ _ _ _ miss
    exact ⟨platform.execution fj,validate_symbol_fall true miss⟩

theorem classifier_frame {p : Placement} {s t : Machine} {base output : Address}
    (frame : RamFrame p s t output) (byte : BitVec 8) :
    RamFrame p s (classified t base byte) output := by
  have upper : RamFrame p s (afterUpper t base byte) output := range_frame (constant_frame frame .upperLimit) .upper byte
  have lower : RamFrame p s (afterLower t base byte) output := range_frame upper .lower byte
  have digit : RamFrame p s (afterDigit t base byte) output := range_frame (constant_frame lower .digitLimit) .digit byte
  have dash : RamFrame p s (afterDash t base byte) output :=
    ram_equal_frame (constant_frame digit .dash) (symbolSite false) byte (symbolByte false) (symbolDisp false)
  have underscore : RamFrame p s (afterUnderscore t base byte) output :=
    ram_equal_frame (constant_frame dash .underscore) (symbolSite true) byte (symbolByte true) (symbolDisp true)
  unfold classified
  split
  · exact upper
  split
  · exact lower
  split
  · exact digit
  split
  · exact dash
  split
  · exact underscore
  · exact (((underscore.writeRegister .nextPC (base+174#64) rfl).writeRegister .nextPC (base+326#64) rfl).writeRegister .PC (base+326#64) rfl)

end Discv5.ENRTextDecode.RISCV64
