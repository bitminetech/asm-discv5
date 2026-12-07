import Proofs.Discv5WakeupARM64ReadInitial

namespace Discv5.Wakeup.ARM64

open Arm64 Discv5.Baseline
open Discv5.Action.ARM64 (sitePC site_advance writeAt add_gpr)
open Discv5.Model.NodeCount.ARM64 (eval_constant write_same write_other)
open Discv5.Bucket.ARM64 (Access)

def requestOffset : Address := 233136

def scanEntry (base : Address) (s : State) : State :=
  let a := writeAt s 9 36528 (sitePC base 15)
  let b := writeAt a 9 requestOffset (sitePC base 16)
  let c := writeAt b 9 requestOffset (sitePC base 17)
  let d := writeAt c 9 requestOffset (sitePC base 18)
  let e := writeAt d 10 (s.readReg64 (.gpr 19) + requestOffset) (sitePC base 19)
  writeAt e 11 32 (sitePC base 20)

private theorem insertRequestOffset (base : Address) (s : State) (imm : BitVec 16) (shift : Nat)
    (old : Address) (known : s.readReg64 (.gpr 9) = old)
    (bits : (old &&& ~~~(0xffff#64 <<< shift)) ||| (imm.zeroExtend 64 <<< shift) = requestOffset) :
    (program base).evalInst (.moveWide .W64 .MOVK (.gpr 9) imm shift) s =
      writeAt s 9 requestOffset (s.pc + 4#64) := by
  change (s.writeReg64 (.gpr 9)
    ((s.readReg64 (.gpr 9) &&& ~~~(0xffff#64 <<< shift)) ||| (imm.zeroExtend 64 <<< shift))).advancePC = _
  rw [known, bits]
  rfl

theorem scan_entry {base stop : Address} {s : State} (cursor : Cursor base stop 14 s) :
    let t := scanEntry base s
    Replay base stop s ([14,15,16,17,18,19].map (plain base)) t ∧ Cursor base stop 20 t ∧
      t.mem = s.mem ∧ slot t = s.readReg64 (.gpr 19) + requestOffset ∧ counter t = 32#64 ∧
      t.readReg64 (.gpr 20) = s.readReg64 (.gpr 20) ∧ t.readReg64 (.gpr 28) = s.readReg64 (.gpr 28) ∧ ContextPreserved s t := by
  let a := writeAt s 9 36528 (sitePC base 15)
  let b := writeAt a 9 requestOffset (sitePC base 16)
  let c := writeAt b 9 requestOffset (sitePC base 17)
  let d := writeAt c 9 requestOffset (sitePC base 18)
  let e := writeAt d 10 (s.readReg64 (.gpr 19) + requestOffset) (sitePC base 19)
  have ea : (program base).evalInst instructions[14]! s = a := by
    refine (eval_constant s 9 36528 (by decide)).trans ?_
    change writeAt s 9 36528 (s.pc + 4#64) = _
    rw [cursor.here, site_advance]
    rfl
  have at15 : Cursor base stop 15 a := cursor.advance rfl rfl rfl
  have eb : (program base).evalInst instructions[15]! a = b := by
    have step : (program base).evalInst instructions[15]! a =
        writeAt a 9 requestOffset (a.pc + 4#64) :=
      insertRequestOffset base a 3 16 36528 (write_same s 9 36528 _ (by decide)) (by decide +kernel)
    rw [step, at15.here, site_advance]
    rfl
  have at16 : Cursor base stop 16 b := at15.advance rfl rfl rfl
  have ec : (program base).evalInst instructions[16]! b = c := by
    have step : (program base).evalInst instructions[16]! b =
        writeAt b 9 requestOffset (b.pc + 4#64) :=
      insertRequestOffset base b 0 32 requestOffset (write_same a 9 requestOffset _ (by decide)) (by decide +kernel)
    rw [step, at16.here, site_advance]
    rfl
  have at17 : Cursor base stop 17 c := at16.advance rfl rfl rfl
  have ed : (program base).evalInst instructions[17]! c = d := by
    have step : (program base).evalInst instructions[17]! c =
        writeAt c 9 requestOffset (c.pc + 4#64) :=
      insertRequestOffset base c 0 48 requestOffset (write_same b 9 requestOffset _ (by decide)) (by decide +kernel)
    rw [step, at17.here, site_advance]
    rfl
  have at18 : Cursor base stop 18 d := at17.advance rfl rfl rfl
  have keepD (reg : BitVec 5) (fixed : reg ≠ 9#5) :
      d.readReg64 (.gpr reg) = s.readReg64 (.gpr reg) :=
    (write_other c 9 reg requestOffset (sitePC base 18) fixed).trans
      ((write_other b 9 reg requestOffset (sitePC base 17) fixed).trans
        ((write_other a 9 reg requestOffset (sitePC base 16) fixed).trans
          (write_other s 9 reg 36528 (sitePC base 15) fixed)))
  have right : d.readReg64 (.gpr 9) = requestOffset := write_same c 9 _ _ (by decide)
  have ee : (program base).evalInst instructions[18]! d = e := by
    change (Discv5.Action.ARM64.program base).evalInst
      (.addSubShift .W64 .ADD (.gpr 10) (.gpr 19) (.gpr 9) .LSL 0) d = _
    rw [add_gpr, keepD 19 (by decide), right]
    change (d.writeReg64 (.gpr 10) _).setPC (d.pc + 4#64) = _
    rw [at18.here, site_advance]
    rfl
  have at19 : Cursor base stop 19 e := at18.advance rfl rfl rfl
  have ef : (program base).evalInst instructions[19]! e = scanEntry base s := by
    refine (eval_constant e 11 32 (by decide)).trans ?_
    change writeAt e 11 32 (e.pc + 4#64) = _
    rw [at19.here, site_advance]
    rfl
  have ra := cursor.step ea (event:=plain base 14)
    (by change (⟨s.pc, none, none⟩ : Access) = _; rw [cursor.here]; rfl)
  have rb := at15.step eb (event:=plain base 15) rfl
  have rc := at16.step ec (event:=plain base 16) rfl
  have rd := at17.step ed (event:=plain base 17) rfl
  have re := at18.step ee (event:=plain base 18) rfl
  have rf := at19.step ef (event:=plain base 19) rfl
  refine ⟨ra.append (rb.append (rc.append (rd.append (re.append rf)))), at19.advance rfl rfl rfl, rfl, ?_, ?_, ?_, ?_, ⟨rfl,rfl,rfl,rfl⟩⟩
  · exact (write_other e 11 10 _ _ (by decide)).trans (write_same d 10 _ _ (by decide))
  · exact write_same e 11 _ _ (by decide)
  · exact (write_other e 11 20 _ _ (by decide)).trans
      ((write_other d 10 20 _ _ (by decide)).trans (keepD 20 (by decide)))
  · exact (write_other e 11 28 _ _ (by decide)).trans
      ((write_other d 10 28 _ _ (by decide)).trans (keepD 28 (by decide)))

end Discv5.Wakeup.ARM64
