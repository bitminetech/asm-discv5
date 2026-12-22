import ImportedProofs.Secp256k1Sign.StepGuardCodeARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000

structure Frame (s t : State) : Prop where
  live : t.status = s.status
  stack : t.sp = s.sp
  memory : t.mem = s.mem
  args : ∀ r : BitVec 5, 19 ≤ r.toNat → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)

structure Guarded (s t : State) : Prop extends Frame s t where
  size : t.readReg64 .x10 = s.readReg64 .x10
  status : t.readReg64 .x0 = s.readReg64 .x0

theorem Guarded.trans {s t u : State} (h : Guarded s t) (k : Guarded t u) : Guarded s u :=
  ⟨⟨k.live.trans h.live,k.stack.trans h.stack,k.memory.trans h.memory,
    fun r a => (k.args r a).trans (h.args r a)⟩,
    k.size.trans h.size,k.status.trans h.status⟩

theorem packetCap_effect (s : State) (base : Word) (pc : s.pc = base+160)
    (read : s.mem.canRead (position s+48) 8 = true) :
    let t := runDecoded packetCap s
    t.pc = base+(if 1280 < s.mem.read64 (position s+48) then 680 else 172) ∧
    t.readReg64 (.gpr 12) = s.mem.read64 (position s+48) ∧ Guarded s t := by
  have ldr : runDecoded [.ldr .W64 .X64 false (.gpr 12) (.Offset (.gpr 24) 48)] s =
      (s.writeReg64 (.gpr 12) (s.mem.read64 (position s+48))).advancePC :=
    read_word s 12 24 48 (by decide) read
  unfold packetCap
  rw [run_cons,ldr,show runDecoded [.addSubImm .W64 .SUBS .xzr (.gpr 12) 1280 false,.bCond .HI 512] _ = _
    from test_imm _ .above (.gpr 12) 1280 512]
  dsimp only
  refine ⟨?_,rfl,⟨⟨rfl,rfl,rfl,fun r hr => ?_⟩,rfl,rfl⟩⟩
  · simp (config := {decide := true}) [tested,Test.taken,State.setPC,State.readReg64,
      RegFile.read,State.advancePC,State.writeReg64,RegFile.write,position,
      pc,BitVec.add_assoc,BitVec.lt_def]
    split_ifs <;> rfl
  · have h12 : r ≠ 12#5 := by bv_omega
    simp [tested,State.setPState,State.setPC,State.advancePC,State.writeReg64,State.readReg64,
      RegFile.write,RegFile.read,h12]

theorem packetFit_effect (s : State) (base : Word) (pc : s.pc = base+172) :
    let t := runDecoded packetFit s
    t.pc = base+(if s.readReg64 .x10 - 56 < s.readReg64 (.gpr 12) then 680 else 184) ∧
    Guarded s t := by
  have sub (u : State) : runDecoded [.addSubImm .W64 .SUB (.gpr 13) .x10 56 false] u =
      (u.writeReg64 (.gpr 13) (u.readReg64 .x10 - 56)).advancePC := by
    have sub : (AddWithCarry64 (u.readReg64 .x10) (~~~(56#64)) true).1 =
        u.readReg64 .x10 - 56 := addWithCarry64_sub _ _
    exact congrArg (fun w => (u.writeReg64 (.gpr 13) w).advancePC) sub
  unfold packetFit
  rw [run_cons,sub,show runDecoded [.addSubShift .W64 .SUBS .xzr (.gpr 12) (.gpr 13) .LSL 0,.bCond .HI 500] _ = _
    from test_reg _ .above (.gpr 12) (.gpr 13) 500]
  dsimp only
  refine ⟨?_,⟨⟨rfl,rfl,rfl,fun r hr => ?_⟩,rfl,rfl⟩⟩
  · simp (config := {decide := true}) [tested,Test.taken,State.setPC,State.readReg64,
      RegFile.read,State.advancePC,State.writeReg64,RegFile.write,
      pc,BitVec.add_assoc,BitVec.lt_def]
    split_ifs <;> rfl
  · have h13 : r ≠ 13#5 := by bv_omega
    simp [tested,State.setPState,State.setPC,State.advancePC,State.writeReg64,State.readReg64,
      RegFile.write,RegFile.read,h13]

theorem packetV4_effect (s : State) (base : Word) (pc : s.pc = base+184)
    (read : s.mem.canRead (position s+24) 8 = true) :
    let t := runDecoded packetV4 s
    t.pc = base+(if s.mem.read64 (position s+24) = 4 then 444 else 196) ∧
    t.readReg64 (.gpr 12) = s.mem.read64 (position s+24) ∧ Guarded s t := by
  have ldr : runDecoded [.ldr .W64 .X64 false (.gpr 12) (.Offset (.gpr 24) 24)] s =
      (s.writeReg64 (.gpr 12) (s.mem.read64 (position s+24))).advancePC :=
    read_word s 12 24 24 (by decide) read
  unfold packetV4
  rw [run_cons,ldr,show runDecoded [.addSubImm .W64 .SUBS .xzr (.gpr 12) 4 false,.bCond .EQ 252] _ = _
    from test_imm _ .same (.gpr 12) 4 252]
  dsimp only
  refine ⟨?_,rfl,⟨⟨rfl,rfl,rfl,fun r hr => ?_⟩,rfl,rfl⟩⟩
  · simp (config := {decide := true}) [tested,Test.taken,State.setPC,State.readReg64,
      RegFile.read,State.advancePC,State.writeReg64,RegFile.write,position,
      pc,BitVec.add_assoc]
    split_ifs <;> rfl
  · have h12 : r ≠ 12#5 := by bv_omega
    simp [tested,State.setPState,State.setPC,State.advancePC,State.writeReg64,State.readReg64,
      RegFile.write,RegFile.read,h12]

theorem packetV6_effect (s : State) (base : Word) (pc : s.pc = base+196) :
    let t := runDecoded packetV6 s
    t.pc = base+(if s.readReg64 (.gpr 12) = 6 then 444 else 204) ∧
    Guarded s t := by
  unfold packetV6
  rw [show runDecoded [.addSubImm .W64 .SUBS .xzr (.gpr 12) 6 false,.bCond .EQ 244] _ = _
    from test_imm _ .same (.gpr 12) 6 244]
  dsimp only
  refine ⟨?_,⟨⟨rfl,rfl,rfl,fun r hr => ?_⟩,rfl,rfl⟩⟩
  · simp (config := {decide := true}) [tested,Test.taken,State.setPC,State.readReg64,
      RegFile.read,
      pc,BitVec.add_assoc]
    split_ifs <;> rfl
  · rfl

theorem rejectFamily_effect (s : State) (base : Word) (pc : s.pc = base+204) :
    let t := runDecoded rejectFamily s
    t.pc = base+680 ∧
    Guarded s t := by
  refine ⟨?_,⟨⟨rfl,rfl,rfl,fun r hr => ?_⟩,rfl,rfl⟩⟩
  · change s.pc + 476 = _
    rw [pc,BitVec.add_assoc]; rfl
  · rfl

end Discv5.Step.ARM64
