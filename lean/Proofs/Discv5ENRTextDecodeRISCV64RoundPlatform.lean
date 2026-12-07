import Proofs.Discv5ENRTextDecodeRISCV64OutputPlatform
import Proofs.Discv5ENRTextDecodeRISCV64Stream

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement)

structure AtDecode (t : Machine) (base remaining text acc destination : Address) (held : Nat) : Prop where
  pc : t.regs.get? .PC = some (base+212#64)
  count : GPR.x19.get t = some remaining
  textReg : GPR.x9.get t = some text
  accReg : GPR.x21.get t = some acc
  heldReg : GPR.x22.get t = some (BitVec.ofNat 64 held)
  destReg : GPR.x20.get t = some destination

private theorem accumulate_frames {p : Placement} {s t : Machine} {base output acc held : Address}
    (frame : RamFrame p s t output) (digit : BitVec 6) :
    RamFrame p s (accumulateShift t base acc) output ∧
    RamFrame p s (accumulateJoin t base acc digit) output ∧
    RamFrame p s (accumulateBits t base acc held digit) output ∧
    RamFrame p s (accumulateThreshold t base acc held digit) output ∧
    RamFrame p s (accumulated t base acc held digit) output := by
  have a : RamFrame p s (accumulateShift t base acc) output :=
    frame.writeLinear .x21 (acc <<< 6) (base+280#64) rfl
  have b : RamFrame p s (accumulateJoin t base acc digit) output :=
    a.writeLinear .x21 (push acc digit) (base+284#64) rfl
  have c : RamFrame p s (accumulateBits t base acc held digit) output :=
    b.writeLinear .x22 (held+6#64) (base+286#64) rfl
  have d : RamFrame p s (accumulateThreshold t base acc held digit) output :=
    c.writeLinear .x17 8 (base+288#64) rfl
  exact ⟨a,b,c,d,d.branch (base+292#64) (base+212#64) ((held+6#64).toNat < 8)⟩

theorem accumulate_from_platform {p : Placement} {s t : Machine} {base input output acc held : Address}
    {digit : BitVec 6} (platform : LinuxPlatform p s base input output) (frame : RamFrame p s t output)
    (pc : t.regs.get? .PC = some (base+278#64)) (value : GPR.x21.get t = some acc)
    (count : GPR.x22.get t = some held) (sextet : GPR.x7.get t = some (digit.zeroExtend 64)) :
    AccumulateGrant p t base acc held digit ∧ RamFrame p s (accumulated t base acc held digit) output := by
  obtain ⟨a,b,c,d,e⟩ := accumulate_frames (base:=base) (acc:=acc) (held:=held) frame digit
  exact ⟨⟨⟨platform.execution frame,pc⟩,value,count,sextet,
    platform.execution a,platform.execution b,platform.execution c,platform.execution d,
    even_code_target platform.entryAlignment 212 (by decide),
    (platform.profile _ (d.writeRegister .nextPC (base+292#64) rfl)).1⟩,e⟩

private theorem held_nat (held : Nat) (small : held < 8) :
    (BitVec.ofNat 64 held + 6#64).toNat = held + 6 := by
  rw [BitVec.toNat_add,BitVec.toNat_ofNat]
  change (held % 2^64 + 6) % 2^64 = _
  rw [Nat.mod_eq_of_lt (by omega : held < 2^64),Nat.mod_eq_of_lt (by omega : held+6 < 2^64)]

theorem round_from_platform {p : Placement} {s t : Machine} {base input output remaining text acc : Address}
    {written held : Nat} {digit : BitVec 6} (platform : OutputPlatform p s base input output)
    (frame : RamFrame p s t output)
    (atState : AtDecode t base remaining text acc (output+24#64 + BitVec.ofNat 64 written) held)
    (read : Span (inputRegion p s input) text 1) (small : held < 8)
    (symbol : alphabet (decodeByte p t text) = some digit)
    (room : 8 ≤ held+6 → 24+written < (capacityWord p s output).toNat) :
    let current := output+24#64 + BitVec.ofNat 64 written
    RoundGrant p t base remaining text acc current held digit ∧
      RamFrame p s (roundResult p t base remaining text acc current held digit) output := by
  intro current
  let linux := platform.toLinuxPlatform
  obtain ⟨fetch,convert⟩ := decode_input_from_platform linux frame atState.pc atState.count atState.textReg read
  let byte := decodeByte p t text
  let loaded := decodeReady t base remaining text byte
  let sextet := decodeSextetState p t base remaining text
  have fl : RamFrame p s loaded output := decode_input_frame frame byte
  have fs : RamFrame p s sextet output := sextet_frame fl byte
  obtain ⟨_,value,pc⟩ := decoded_sextet convert symbol
  have a : GPR.x21.get sextet = some acc :=
    (sextet_keeps loaded base byte .x21 (by decide) (by decide) (by decide)).trans
      ((decode_input_keeps t base remaining text byte .x21 (by decide) (by decide) (by decide) (by decide)).trans atState.accReg)
  have bits : GPR.x22.get sextet = some (BitVec.ofNat 64 held) :=
    (sextet_keeps loaded base byte .x22 (by decide) (by decide) (by decide)).trans
      ((decode_input_keeps t base remaining text byte .x22 (by decide) (by decide) (by decide) (by decide)).trans atState.heldReg)
  have out : GPR.x20.get sextet = some current :=
    (sextet_keeps loaded base byte .x20 (by decide) (by decide) (by decide)).trans
      ((decode_input_keeps t base remaining text byte .x20 (by decide) (by decide) (by decide) (by decide)).trans atState.destReg)
  obtain ⟨accGrant,accFrame⟩ := accumulate_from_platform linux fs pc a bits value
  have save : ∀ due : 8 ≤ held+6,
      EmitGrant p (roundAccumulated p t base remaining text acc held digit) base (push acc digit)
        (BitVec.ofNat 64 held + 6#64) current ∧
      RamFrame p s (emitted p (roundAccumulated p t base remaining text acc held digit) base
        (push acc digit) (BitVec.ofNat 64 held + 6#64) current) output := by
    intro due
    have emitPC := accumulated_pc sextet base acc (BitVec.ofNat 64 held) digit
    rw [held_nat held small,if_neg (by omega)] at emitPC
    exact emit_from_platform platform accFrame emitPC (accumulated_held _ _ _ _ _)
      (accumulated_value _ _ _ _ _)
      ((accumulated_keeps sextet base acc (BitVec.ofNat 64 held) digit .x20
        (by decide) (by decide) (by decide)).trans out) (room due)
  refine ⟨⟨fetch,symbol,convert,accGrant,fun due => (save due).1⟩,?_⟩
  unfold roundResult
  split
  · exact accFrame
  · exact (save (by omega)).2

private theorem emitted_read {p : Placement} {s : Machine} {base value bits output : Address} (r : GPR) :
    r.get (emitStored p s base value bits output) = r.get (emitShifted s base value bits) := by
  unfold emitStored
  dsimp only
  rw [GPR.get_pc]
  change r.get (put (emitShifted s base value bits) .nextPC (base+302#64)) = _
  rw [GPR.get_next]

private theorem emitted_advanced_read {p : Placement} {s : Machine} {base value bits output : Address} (r : GPR) :
    r.get (emitted p s base value bits output) = r.get (emitAdvanced p s base value bits output) := by
  unfold emitted
  rw [GPR.get_pc,GPR.get_next,GPR.get_next]

theorem emitted_keeps (p : Placement) (s : Machine) (base value bits output : Address) (r : GPR)
    (r6 : r ≠ .x6) (r20 : r ≠ .x20) (r22 : r ≠ .x22) :
    r.get (emitted p s base value bits output) = r.get s := by
  have before : r.get (emitCount s base bits) = r.get s := linear_get_other s .x22 r (bits-8#64) _ r22
  have shift : r.get (emitShifted s base value bits) = r.get s :=
    (linear_get_other (emitCount s base bits) .x6 r _ _ r6).trans before
  have store : r.get (emitStored p s base value bits output) = r.get s := (emitted_read r).trans shift
  rw [emitted_advanced_read]
  exact (linear_get_other (emitStored p s base value bits output) .x20 r (output+1#64) _ r20).trans store

theorem emitted_registers (p : Placement) (s : Machine) (base value bits output : Address) :
    GPR.x22.get (emitted p s base value bits output) = some (bits-8#64) ∧
      GPR.x20.get (emitted p s base value bits output) = some (output+1#64) := by
  have count : GPR.x22.get (emitCount s base bits) = some (bits-8#64) :=
    linear_get_same s .x22 (bits-8#64) _ (by decide)
  have shifted : GPR.x22.get (emitShifted s base value bits) = some (bits-8#64) :=
    (linear_get_other (emitCount s base bits) .x6 .x22 _ _ (by decide)).trans count
  have stored : GPR.x22.get (emitStored p s base value bits output) = some (bits-8#64) :=
    (emitted_read .x22).trans shifted
  rw [emitted_advanced_read,emitted_advanced_read]
  exact ⟨(linear_get_other (emitStored p s base value bits output) .x20 .x22 _ _ (by decide)).trans stored,
    linear_get_same (emitStored p s base value bits output) .x20 (output+1#64) _ (by decide)⟩

theorem round_keeps (p : Placement) (s : Machine) (base remaining text acc output : Address) (held : Nat)
    (digit : BitVec 6) (r : GPR)
    (r6 : r ≠ .x6) (r7 : r ≠ .x7) (r9 : r ≠ .x9) (r17 : r ≠ .x17) (r19 : r ≠ .x19)
    (r20 : r ≠ .x20) (r21 : r ≠ .x21) (r22 : r ≠ .x22) (r28 : r ≠ .x28) :
    r.get (roundResult p s base remaining text acc output held digit) = r.get s := by
  let byte := decodeByte p s text
  let state := decodeReady s base remaining text byte
  let symbol := decodeSextetState p s base remaining text
  let pushState := roundAccumulated p s base remaining text acc held digit
  have start := decode_input_keeps s base remaining text byte r r6 r9 r19 r28
  have read : r.get symbol = r.get s := (sextet_keeps state base byte r r7 r17 r28).trans start
  have push : r.get pushState = r.get s :=
    (accumulated_keeps symbol base acc (BitVec.ofNat 64 held) digit r r21 r22 r17).trans read
  unfold roundResult
  split
  · exact push
  · exact (emitted_keeps p pushState base _ _ output r r6 r20 r22).trans push

theorem round_next {p : Placement} {s : Machine} {base remaining text acc output : Address} {held : Nat}
    {digit : BitVec 6} (state : AtDecode s base remaining text acc output held)
    (grant : RoundGrant p s base remaining text acc output held digit)
    (due : remaining ≠ 0#64) (small : held < 8) :
    AtDecode (roundResult p s base remaining text acc output held digit) base (remaining-1#64) (text+1#64)
      (push acc digit) (streamOutput output held) (streamHeld held) := by
  obtain ⟨_,nextPC,_⟩ := decode_round grant due small
  let byte := decodeByte p s text
  let symbol := decodeSextetState p s base remaining text
  let a := roundAccumulated p s base remaining text acc held digit
  have inputRegs := decode_input_next_regs s base remaining text byte
  have text' : GPR.x9.get symbol = some (text+1#64) :=
    (sextet_keeps _ base byte .x9 (by decide) (by decide) (by decide)).trans inputRegs.1
  have length' : GPR.x19.get symbol = some (remaining-1#64) :=
    (sextet_keeps _ base byte .x19 (by decide) (by decide) (by decide)).trans inputRegs.2
  have out : GPR.x20.get symbol = some output :=
    (sextet_keeps _ base byte .x20 (by decide) (by decide) (by decide)).trans
      ((decode_input_keeps s base remaining text byte .x20 (by decide) (by decide) (by decide) (by decide)).trans state.destReg)
  have nextIn : GPR.x9.get a = some (text+1#64) :=
    (accumulated_keeps symbol base acc (BitVec.ofNat 64 held) digit .x9 (by decide) (by decide) (by decide)).trans text'
  have nextRemaining : GPR.x19.get a = some (remaining-1#64) :=
    (accumulated_keeps symbol base acc (BitVec.ofNat 64 held) digit .x19 (by decide) (by decide) (by decide)).trans length'
  have nextOut : GPR.x20.get a = some output :=
    (accumulated_keeps symbol base acc (BitVec.ofNat 64 held) digit .x20 (by decide) (by decide) (by decide)).trans out
  have nextValue : GPR.x21.get a = some (push acc digit) := accumulated_value _ _ _ _ _
  have nextHeld : GPR.x22.get a = some (BitVec.ofNat 64 held + 6#64) := accumulated_held _ _ _ _ _
  have bitsPlus : BitVec.ofNat 64 held + 6#64 = BitVec.ofNat 64 (held+6) := by rw [BitVec.ofNat_add]
  unfold roundResult at nextPC
  unfold roundResult streamHeld streamOutput
  by_cases skip : held+6 < 8
  · rw [if_pos skip,if_pos skip,if_pos skip]
    rw [if_pos skip] at nextPC
    exact ⟨nextPC,nextRemaining,nextIn,nextValue,nextHeld.trans (congrArg some bitsPlus),nextOut⟩
  · rw [if_neg skip,if_neg skip,if_neg skip]
    rw [if_neg skip] at nextPC
    have bitsMinus : BitVec.ofNat 64 held + 6#64 - 8#64 = BitVec.ofNat 64 (held+6-8) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub,held_nat held small,BitVec.toNat_ofNat]
      change (2^64 - 8 + (held + 6)) % 2^64 = (held+6-8) % 2^64
      omega
    let bits := BitVec.ofNat 64 held + 6#64
    have regs := emitted_registers p a base (push acc digit) bits output
    exact ⟨nextPC,
      (emitted_keeps p a base _ bits output .x19 (by decide) (by decide) (by decide)).trans nextRemaining,
      (emitted_keeps p a base _ bits output .x9 (by decide) (by decide) (by decide)).trans nextIn,
      (emitted_keeps p a base _ bits output .x21 (by decide) (by decide) (by decide)).trans nextValue,
      regs.1.trans (congrArg some bitsMinus),regs.2⟩

end Discv5.ENRTextDecode.RISCV64
