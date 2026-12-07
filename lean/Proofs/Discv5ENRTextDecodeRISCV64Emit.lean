import Proofs.Discv5ENRTextDecodeRISCV64Accumulate

noncomputable section

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement)
open Discv5.StoreBE.RISCV64 (OrdinaryByteWrite patchRAM)

def emitCount (s : Machine) (base bits : Address) :=
  linear s .x22 (bits-8#64) (base+294#64)

def emitValue (value bits : Address) := value >>> ((bits-8#64).truncate 6).toNat

def emitShifted (s : Machine) (base value bits : Address) :=
  linear (emitCount s base bits) .x6 (emitValue value bits) (base+298#64)

def emitStored (p : Placement) (s : Machine) (base value bits output : Address) :=
  let stage := put (emitShifted s base value bits) .nextPC (base+302#64)
  put (patchRAM stage (p.physical output) ((emitValue value bits).truncate 8)) .PC (base+302#64)

def emitAdvanced (p : Placement) (s : Machine) (base value bits output : Address) :=
  linear (emitStored p s base value bits output) .x20 (output+1#64) (base+304#64)

def emitted (p : Placement) (s : Machine) (base value bits output : Address) :=
  let stage := put (emitAdvanced p s base value bits output) .nextPC (base+306#64)
  put (put stage .nextPC (base+212#64)) .PC (base+212#64)

structure EmitGrant (p : Placement) (s : Machine) (base value bits output : Address) : Prop where
  start : Cursor p base 95 s
  heldReg : GPR.x22.get s = some bits
  accReg : GPR.x21.get s = some value
  outputReg : GPR.x20.get s = some output
  shift : ExecutionBoundary p (emitCount s base bits) base
  store : ExecutionBoundary p (emitShifted s base value bits) base
  ram : OrdinaryByteWrite (put (emitShifted s base value bits) .nextPC (base+302#64)) output (p.physical output)
  advance : ExecutionBoundary p (emitStored p s base value bits output) base
  jump : ExecutionBoundary p (emitAdvanced p s base value bits output) base
  aligned : Sail.BitVec.access (base+212#64) 0 = 0#1
  compressed : let stage := put (emitAdvanced p s base value bits output) .nextPC (base+306#64)
    (currentlyEnabled .Ext_Zca).run stage = .ok true stage

theorem emitted_reference (value : Address) (held : Nat) (small : held < 8) (enough : 8 ≤ held + 6) :
    (emitValue value (BitVec.ofNat 64 held + 6#64)).truncate 8 =
      (value >>> (held + 6 - 8)).truncate 8 := by
  unfold emitValue
  have bits : BitVec.ofNat 64 held + 6#64 - 8#64 = BitVec.ofNat 64 (held+6-8) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub,BitVec.toNat_add]
    change (2^64 - 8 + (held % 2^64 + 6) % 2^64) % 2^64 = (held+6-8) % 2^64
    rw [Nat.mod_eq_of_lt (show held < 2^64 by omega), Nat.mod_eq_of_lt (show held+6 < 2^64 by omega)]
    omega
  rw [bits]
  have idx : ((BitVec.ofNat 64 (held + 6 - 8)).truncate 6).toNat = held + 6 - 8 := by
    rw [BitVec.truncate,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show held+6-8 < 2^64 by omega),Nat.mod_eq_of_lt (show held+6-8 < 2^6 by omega)]
  rw [idx]

def emitStoreTrace (base output : Address) : List PublicAccess :=
  pcEvents base [292,294] ++ [dataWriteEvent base 298 output 1] ++ pcEvents base [302,304]

theorem emit_byte_observed {p : Placement} {s : Machine} {base value bits output : Address}
    (h : EmitGrant p s base value bits output) :
    ObservedSteps base s (emitStoreTrace base output) (emitted p s base value bits output) := by
  have p95 : sitePC base 95 + BitVec.ofNat 64 (siteAt 95).encoding.width = base+294#64 := by
    change base + 292#64 + 2#64 = _
    rw [BitVec.add_assoc]
    rfl
  have first : (retireWithin base).run s = .ok true (emitCount s base bits) := by
    have step := addi_at 95 .x22 .x22 (-8#12) bits h.start rfl h.heldReg
    have sub : bits + (-8#12).signExtend 64 = bits-8#64 := by rw [BitVec.sub_eq_add_neg]; rfl
    dsimp only at step
    rw [p95,sub] at step
    exact step
  let a := emitCount s base bits
  have aPC : a.regs.get? .PC = some (sitePC base 96) := read_put _ _ _
  have amount : GPR.x22.get a = some (bits-8#64) := linear_get_same _ _ _ _ (by decide)
  have valueA : GPR.x21.get a = some value :=
    (linear_get_other _ _ _ _ _ (by decide)).trans h.accReg
  have p96 : sitePC base 96 + BitVec.ofNat 64 (siteAt 96).encoding.width = base+298#64 := by
    change base + 294#64 + 4#64 = _
    rw [BitVec.add_assoc]
    rfl
  have second : (retireWithin base).run a = .ok true (emitShifted s base value bits) := by
    have step := binary_at 96 .shiftRight .x21 .x22 .x6 value (bits-8#64) ⟨h.shift,aPC⟩ rfl valueA amount
    dsimp only at step
    rw [p96] at step
    exact step
  let b := emitShifted s base value bits
  have bPC : b.regs.get? .PC = some (sitePC base 97) := read_put _ _ _
  have byte : GPR.x6.get b = some (emitValue value bits) := linear_get_same _ _ _ _ (by decide)
  have out : GPR.x20.get b = some output :=
    (linear_get_other _ _ _ _ _ (by decide)).trans ((linear_get_other _ _ _ _ _ (by decide)).trans h.outputReg)
  have p97 : sitePC base 97 + BitVec.ofNat 64 (siteAt 97).encoding.width = base+302#64 := by
    change base + 298#64 + 4#64 = _
    rw [BitVec.add_assoc]
    rfl
  have third : (retireWithin base).run b = .ok true (emitStored p s base value bits output) := by
    have step := store_byte_at 97 .x6 .x20 0 ⟨h.store,bPC⟩ rfl byte out
      (show output + (0#12).signExtend 64 = output from BitVec.add_zero _) (by
        dsimp only
        rw [p97]
        exact h.ram)
    dsimp only at step
    rw [p97] at step
    exact step
  let c := emitStored p s base value bits output
  have cPC : c.regs.get? .PC = some (sitePC base 98) := read_put _ _ _
  have cout : GPR.x20.get c = some output := by
    unfold c emitStored
    dsimp only
    rw [GPR.get_pc]
    change GPR.x20.get (put b .nextPC (base+302#64)) = some output
    rw [GPR.get_next]
    exact out
  have p98 : sitePC base 98 + BitVec.ofNat 64 (siteAt 98).encoding.width = base+304#64 := by
    change base + 302#64 + 2#64 = _
    rw [BitVec.add_assoc]
    rfl
  have fourth : (retireWithin base).run c = .ok true (emitAdvanced p s base value bits output) := by
    have step := addi_at 98 .x20 .x20 1 output ⟨h.advance,cPC⟩ rfl cout
    dsimp only at step
    rw [p98] at step
    exact step
  let d := emitAdvanced p s base value bits output
  have dPC : d.regs.get? .PC = some (sitePC base 99) := read_put _ _ _
  have target : sitePC base 99 + (-92#21).signExtend 64 = base+212#64 := by
    change base + 304#64 + (-92#64) = _
    rw [BitVec.add_assoc]
    rfl
  have fall : sitePC base 99 + BitVec.ofNat 64 (siteAt 99).encoding.width = base+306#64 := by
    change base + 304#64 + 2#64 = _
    rw [BitVec.add_assoc]
    rfl
  have aligned : Sail.BitVec.access (sitePC base 99 + (-92#21).signExtend 64) 0 = 0#1 := by
    rw [target]
    exact h.aligned
  have fifth : (retireWithin base).run d = .ok true (emitted p s base value bits output) := by
    have step := jump_at 99 (-92#21) ⟨h.jump,dPC⟩ rfl aligned (by dsimp only; rw [fall]; exact h.compressed)
    dsimp only at step
    rw [target,fall] at step
    exact step
  have aSeen := one_plain 95 h.start.ordinary h.start.pc first rfl
  have bSeen := one_plain 96 h.shift aPC second rfl
  have cSeen := one_observed 97 h.store bPC third
  have event := scalar_write_event (s:=b) (base:=base) (i:=97) (dst:=.x20) (src:=GPR.x6.index)
    (imm:=0#12) (width:=1) rfl out
  change scalarAccess b (sitePC base 97) (siteAt 97).encoding.width (siteAt 97).scalar =
    dataWriteEvent base 298 (output+0#64) 1 at event
  rw [BitVec.add_zero] at event
  rw [event] at cSeen
  have dSeen := one_plain 98 h.advance cPC fourth rfl
  have eSeen := one_plain 99 h.jump dPC fifth rfl
  exact aSeen.append (bSeen.append (cSeen.append (dSeen.append eSeen)))

theorem emit_byte {p : Placement} {s : Machine} {base value bits output : Address}
    (h : EmitGrant p s base value bits output) :
    RunsFor base 5 s (emitted p s base value bits output) :=
  (emit_byte_observed h).monitored


theorem emit_memory (p : Placement) (s : Machine) (base value bits output : Address) :
    (emitted p s base value bits output).mem =
      (patchRAM s (p.physical output) ((emitValue value bits).truncate 8)).mem := by
  have m1 : (emitCount s base bits).mem = s.mem := linear_memory s .x22 (bits-8#64) (base+294#64)
  have m2 : (emitShifted s base value bits).mem = (emitCount s base bits).mem :=
    linear_memory (emitCount s base bits) .x6 (emitValue value bits) (base+298#64)
  have m3 : (emitAdvanced p s base value bits output).mem = (emitStored p s base value bits output).mem :=
    linear_memory (emitStored p s base value bits output) .x20 (output+1#64) (base+304#64)
  have last : (emitted p s base value bits output).mem = (emitAdvanced p s base value bits output).mem := rfl
  rw [last,m3]
  change (emitShifted s base value bits).mem.insert (p.physical output).toNat ((emitValue value bits).truncate 8) =
    s.mem.insert (p.physical output).toNat ((emitValue value bits).truncate 8)
  rw [m2,m1]

end Discv5.ENRTextDecode.RISCV64
