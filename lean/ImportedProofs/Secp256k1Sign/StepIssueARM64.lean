import ImportedProofs.Secp256k1Sign.StepDispatchCodeARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000

open Crypto.X25519.Mul.ARM64 (mov)

structure Issued (base : Word) (s t : State) : Prop where
  pc : t.pc = base+592
  live : t.status = s.status
  cursor : position t = position s + sizeWord s
  stop : limit t = limit s
  arg : t.readReg64 .x0 = s.readReg64 (.gpr 22)
  event : t.readReg64 .x1 = position s
  saved : t.readReg64 (.gpr 27) = position s
  kind : t.readReg64 .x9 = kindWord s
  stack : t.sp = s.sp
  memory : t.mem = s.mem
  args : ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat < 24 →
    t.readReg64 (.gpr r) = s.readReg64 (.gpr r)

theorem issue_effect (s : State) (base : Word) (pc : s.pc = base+568)
    (size : s.mem.canRead (position s) 8 = true)
    (kind : s.mem.canRead (position s+8) 8 = true) :
    Issued base s (runDecoded issue s) := by
  let a := (s.writeReg64 (.gpr 27) (position s)).advancePC
  let b := (a.writeReg64 .x9 (sizeWord s)).advancePC
  let c := (b.writeReg64 (.gpr 24) (position s + sizeWord s)).advancePC
  have save : runDecoded [mov (.gpr 27) (.gpr 24)] s = a := move_effect s 27 24
  have load : runDecoded [.ldr .W64 .X64 false .x9 (.Offset (.gpr 27) 0)] a = b := by
    have h : a.mem.canRead (a.readReg64 (.gpr 27) + 0#64) 8 = true := by
      rw [show a.readReg64 (.gpr 27) = position s from rfl,BitVec.add_zero];exact size
    have r := read_word a 9 27 0#64 (by decide) h
    rw [BitVec.add_zero] at r
    exact r
  have advanceCursor : runDecoded [.addSubShift .W64 .ADD (.gpr 24) (.gpr 24) .x9 .LSL 0] b = c :=
    plus b (.gpr 24) (.gpr 24) .x9
  have read : runDecoded [.ldr .W64 .X64 false .x9 (.Offset (.gpr 27) 8)] c =
      (c.writeReg64 .x9 (kindWord s)).advancePC := read_word c 9 27 8 (by decide) kind
  have ctx (u : State) : runDecoded [mov .x0 (.gpr 22)] u =
      (u.writeReg64 .x0 (u.readReg64 (.gpr 22))).advancePC := move_effect u 0 22
  have item (u : State) : runDecoded [mov .x1 (.gpr 27)] u =
      (u.writeReg64 .x1 (u.readReg64 (.gpr 27))).advancePC := move_effect u 1 27
  rw [issue,run_cons,save,run_cons,load,run_cons,advanceCursor,run_cons,read,
      run_cons,ctx,item]
  constructor
  case args =>
    intro r lo hi
    have h0 : r ≠ 0#5 := by bv_omega
    have h1 : r ≠ 1#5 := by bv_omega
    have h9 : r ≠ 9#5 := by bv_omega
    have h24 : r ≠ 24#5 := by bv_omega
    have h27 : r ≠ 27#5 := by bv_omega
    simp [a,b,c,State.advancePC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,
      h0,h1,h9,h24,h27]
  case pc => simp [a,b,c,State.advancePC,State.writeReg64,pc,BitVec.add_assoc]
  all_goals rfl

end Discv5.Step.ARM64
