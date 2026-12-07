import Proofs.Discv5ENRTextDecodeRISCV64Capacity

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement codeView)

def decodeGuard (s : Machine) (base remaining : Address) :=
  let stage := put s .nextPC (base+216#64)
  if remaining = 0#64 then put (put stage .nextPC (base+306#64)) .PC (base+306#64)
  else put stage .PC (base+216#64)

structure DecodeGuardGrant (p : Placement) (s : Machine) (base remaining : Address) : Prop where
  cursor : Cursor p base 70 s
  count : GPR.x19.get s = some remaining
  aligned : Sail.BitVec.access (base+306#64) 0 = 0#1
  compressed : let stage := put s .nextPC (base+216#64)
    (currentlyEnabled .Ext_Zca).run stage = .ok true stage

theorem decode_guard {p : Placement} {s : Machine} {base remaining : Address}
    (h : DecodeGuardGrant p s base remaining) :
    (retireWithin base).run s = .ok true (decodeGuard s base remaining) := by
  have fall : sitePC base 70 + BitVec.ofNat 64 (siteAt 70).encoding.width = base+216#64 := by
    change base + 212#64 + 4#64 = _
    rw [BitVec.add_assoc]
    rfl
  have target : sitePC base 70 + (94#13).signExtend 64 = base+306#64 := by
    change base + 212#64 + 94#64 = _
    rw [BitVec.add_assoc]
    rfl
  have aligned : Sail.BitVec.access (sitePC base 70 + (94#13).signExtend 64) 0 = 0#1 := by
    rw [target]
    exact h.aligned
  have step := branch_at 70 .equal .x19 .x0 (94#13) remaining (0#64) h.cursor rfl h.count rfl aligned (by
    dsimp only
    rw [fall]
    exact h.compressed)
  dsimp only at step
  rw [fall,target] at step
  unfold decodeGuard
  by_cases exhausted : remaining = 0#64
  · rw [if_pos exhausted]
    have test : Guard.equal.test remaining (0#64) = true := beq_iff_eq.mpr exhausted
    simpa only [test,if_true] using step
  · rw [if_neg exhausted]
    have test : Guard.equal.test remaining (0#64) = false :=
      Bool.eq_false_iff.mpr (fun yes => exhausted (beq_iff_eq.mp yes))
    simpa only [test,Bool.false_eq_true,if_false] using step

theorem decode_guard_mem (s : Machine) (base rem : Address) :
    (decodeGuard s base rem).mem = s.mem := by
  unfold decodeGuard
  split <;> rfl

theorem decode_guard_keeps (s : Machine) (base rem : Address) (r : GPR) :
    r.get (decodeGuard s base rem) = r.get s := by
  unfold decodeGuard
  split <;> simp only [GPR.get_pc,GPR.get_next]

theorem decode_guard_pc (s : Machine) (base rem : Address) :
    (decodeGuard s base rem).regs.get? .PC = some (if rem = 0#64 then base+306#64 else base+216#64) := by
  unfold decodeGuard
  split <;> simp only [*] <;> exact read_put _ _ _

def decodeLoaded (s : Machine) (base remaining : Address) (byte : BitVec 8) :=
  linear (decodeGuard s base remaining) .x6 (byte.zeroExtend 64) (base+220#64)

def decodeAdvanced (s : Machine) (base remaining text : Address) (byte : BitVec 8) :=
  linear (decodeLoaded s base remaining byte) .x9 (text+1#64) (base+222#64)

def decodeRemaining (s : Machine) (base remaining text : Address) (byte : BitVec 8) :=
  linear (decodeAdvanced s base remaining text byte) .x19 (remaining-1#64) (base+224#64)

def decodeReady (s : Machine) (base remaining text : Address) (byte : BitVec 8) :=
  linear (decodeRemaining s base remaining text byte) .x28 26 (base+226#64)

def decodeByte (p : Placement) (s : Machine) (text : Address) : BitVec 8 := (codeView p s).byteAt text

structure DecodeInputGrant (p : Placement) (s : Machine) (base remaining text : Address) : Prop where
  guard : DecodeGuardGrant p s base remaining
  ptr : GPR.x9.get s = some text
  load : ExecutionBoundary p (decodeGuard s base remaining) base
  read : ReadBoundary p (put (decodeGuard s base remaining) .nextPC (base+220#64)) text 1
  advance : ExecutionBoundary p (decodeLoaded s base remaining (decodeByte p s text)) base
  reset : ExecutionBoundary p (decodeAdvanced s base remaining text (decodeByte p s text)) base
  limit : ExecutionBoundary p (decodeRemaining s base remaining text (decodeByte p s text)) base

def decodeInputTrace (base text : Address) : List PublicAccess :=
  [pcEvent base 212,dataReadEvent base 216 text 1] ++ pcEvents base [220,222,224]

theorem decode_input_observed {p : Placement} {s : Machine} {base remaining text : Address}
    (h : DecodeInputGrant p s base remaining text) (due : remaining ≠ 0#64) :
    ObservedSteps base s (decodeInputTrace base text) (decodeReady s base remaining text (decodeByte p s text)) := by
  let a := decodeGuard s base remaining
  let readStage := put a .nextPC (base+220#64)
  let byte := decodeByte p s text
  have first := decode_guard h.guard
  have aPC : a.regs.get? .PC = some (sitePC base 71) := by
    have pc := decode_guard_pc s base remaining
    rw [if_neg due] at pc
    exact pc
  have ptr : GPR.x9.get readStage = some text :=
    (GPR.get_next _ _ _).trans ((decode_guard_keeps _ _ _ _).trans h.ptr)
  have read := loadByte_from_grant h.read .x9 0 ptr (BitVec.add_zero _)
  have mem := decode_guard_mem s base remaining
  have readByte : (codeView p readStage).byteAt text = byte := by
    unfold byte decodeByte codeView Discv5.Copy.RISCV64.virtualMemory
    rw [show readStage.mem = s.mem from mem]
  rw [readByte] at read
  have next71 : sitePC base 71 + BitVec.ofNat 64 (siteAt 71).encoding.width = base+220#64 := by
    change base + 216#64 + 4#64 = _
    rw [BitVec.add_assoc]
    rfl
  have second : (retireWithin base).run a = .ok true (decodeLoaded s base remaining byte) := by
    have step := byte_load_at 71 .x9 .x6 0 byte ⟨h.load,aPC⟩ rfl (by dsimp only; rw [next71]; exact read)
    dsimp only at step
    rw [next71] at step
    exact step
  let b := decodeLoaded s base remaining byte
  have bPC : b.regs.get? .PC = some (sitePC base 72) := read_put _ _ _
  have bPtr : GPR.x9.get b = some text :=
    (linear_get_other _ _ _ _ _ (by decide)).trans ((decode_guard_keeps _ _ _ _).trans h.ptr)
  have next72 : sitePC base 72 + BitVec.ofNat 64 (siteAt 72).encoding.width = base+222#64 := by
    change base + 220#64 + 2#64 = _
    rw [BitVec.add_assoc]
    rfl
  have third : (retireWithin base).run b = .ok true (decodeAdvanced s base remaining text byte) := by
    have step := addi_at 72 .x9 .x9 1 text ⟨h.advance,bPC⟩ rfl bPtr
    dsimp only at step
    rw [next72] at step
    exact step
  let c := decodeAdvanced s base remaining text byte
  have cPC : c.regs.get? .PC = some (sitePC base 73) := read_put _ _ _
  have bCount : GPR.x19.get b = some remaining :=
    (linear_get_other _ _ _ _ _ (by decide)).trans ((decode_guard_keeps _ _ _ _).trans h.guard.count)
  have cCount : GPR.x19.get c = some remaining := (linear_get_other _ _ _ _ _ (by decide)).trans bCount
  have next73 : sitePC base 73 + BitVec.ofNat 64 (siteAt 73).encoding.width = base+224#64 := by
    change base + 222#64 + 2#64 = _
    rw [BitVec.add_assoc]
    rfl
  have fourth : (retireWithin base).run c = .ok true (decodeRemaining s base remaining text byte) := by
    have step := addi_at 73 .x19 .x19 (-1#12) remaining ⟨h.reset,cPC⟩ rfl cCount
    have sub : remaining + (-1#12).signExtend 64 = remaining-1#64 := by rw [BitVec.sub_eq_add_neg]; rfl
    dsimp only at step
    rw [next73,sub] at step
    exact step
  let d := decodeRemaining s base remaining text byte
  have dPC : d.regs.get? .PC = some (sitePC base 74) := read_put _ _ _
  have next74 : sitePC base 74 + BitVec.ofNat 64 (siteAt 74).encoding.width = base+226#64 := by
    change base + 224#64 + 2#64 = _
    rw [BitVec.add_assoc]
    rfl
  have fifth : (retireWithin base).run d = .ok true (decodeReady s base remaining text byte) := by
    have step := addi_at 74 .x0 .x28 26 0 ⟨h.limit,dPC⟩ rfl rfl
    dsimp only at step
    rw [next74] at step
    exact step
  have aSeen := one_plain 70 h.guard.cursor.ordinary h.guard.cursor.pc first rfl
  have bSeen := one_observed 71 h.load aPC second
  have ptr0 : GPR.x9.get a = some text := (decode_guard_keeps _ _ _ _).trans h.ptr
  have event := scalar_read_event (s:=a) (base:=base) (i:=71) (src:=.x9) (dst:=GPR.x6.index)
    (imm:=0#12) (width:=1) (unsigned:=true) rfl ptr0
  change scalarAccess a (sitePC base 71) (siteAt 71).encoding.width (siteAt 71).scalar =
    dataReadEvent base 216 (text+0#64) 1 at event
  rw [BitVec.add_zero] at event
  rw [event] at bSeen
  have cSeen := one_plain 72 h.advance bPC third rfl
  have dSeen := one_plain 73 h.reset cPC fourth rfl
  have eSeen := one_plain 74 h.limit dPC fifth rfl
  exact aSeen.append (bSeen.append (cSeen.append (dSeen.append eSeen)))

theorem decode_input {p : Placement} {s : Machine} {base remaining text : Address}
    (h : DecodeInputGrant p s base remaining text) (due : remaining ≠ 0#64) :
    RunsFor base 5 s (decodeReady s base remaining text (decodeByte p s text)) :=
  (decode_input_observed h due).monitored

theorem decode_input_memory (s : Machine) (base remaining text : Address) (byte : BitVec 8) :
    (decodeReady s base remaining text byte).mem = s.mem := by
  have m0 := decode_guard_mem s base remaining
  have m1 := linear_memory (decodeGuard s base remaining) .x6 (byte.zeroExtend 64) (base+220#64)
  have m2 := linear_memory (decodeLoaded s base remaining byte) .x9 (text+1#64) (base+222#64)
  have m3 := linear_memory (decodeAdvanced s base remaining text byte) .x19 (remaining-1#64) (base+224#64)
  have m4 := linear_memory (decodeRemaining s base remaining text byte) .x28 26 (base+226#64)
  exact m4.trans (m3.trans (m2.trans (m1.trans m0)))

end Discv5.ENRTextDecode.RISCV64
