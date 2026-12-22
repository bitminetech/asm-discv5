import ImportedProofs.Secp256k1Sign.DatagramDataTraceARM64

namespace Discv5.OnDatagram.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Discv5.RecordBuild.ARM64 (observation read_word)
open Discv5.RecordChange.ARM64 (event_cons linear leave_events)
open Discv5.IDVerify.ARM64 (move_effect address_effect run_cons)
open private imm from ImportedProofs.Secp256k1Sign.DatagramOpenARM64

set_option maxHeartbeats 5200000
set_option maxRecDepth 50000

theorem family_events (s : State) (base : Word) (pc : s.pc = base + 52)
    (read : s.mem.canRead (incoming s + 40) 8 = true) :
    decodedEvents (familyTest ++ [.bCond .NE 12]) s =
      [observation s.pc (s.pc+4) s.sp s.sp [⟨false,incoming s+40,8⟩],
       observation (s.pc+4) (s.pc+4+4) s.sp s.sp,
       observation (s.pc+4+4) (base + if familyWord s = 4#64 then 64 else 72) s.sp s.sp] := by
  have f := family_effect s base pc read
  have load : runDecoded [.ldr .W64 .X64 false .x9 (.Offset (.gpr 28) 40)] s =
      (s.writeReg64 .x9 (familyWord s)).advancePC := read_word s 9 28 40 (by decide) read
  have final : decodedEvents (familyTest ++ [.bCond .NE 12]) s =
      [observation s.pc (s.pc+4) s.sp s.sp [⟨false,incoming s+40,8⟩],
       observation (s.pc+4) (s.pc+4+4) s.sp s.sp,
       observation (s.pc+4+4) (dispatch s).pc s.sp (dispatch s).sp] := by
    simp only [familyTest,dispatch,List.cons_append,List.nil_append]
    conv => rhs; rw [run_cons,load]
    rw [event_cons,load]
    rfl
  rw [final,f.1,f.2.2.2.1]

theorem clear_events (s : State)
    (lo : s.mem.canWrite (incoming s + 52) 4 = true)
    (hi : (s.mem.write32 (incoming s + 52) 0).canWrite (incoming s + 56) 8 = true) :
    decodedEvents clear s =
      linear s.pc s.sp [[⟨true,incoming s+52,4⟩],[⟨true,incoming s+56,8⟩]] := by
  have first : runDecoded [.str .W32 .xzr (.Offset (.gpr 28) 52)] s =
      (s.setMem (s.mem.write32 (s.readReg64 (.gpr 28) + 52) 0)).advancePC := by
    simp [runDecoded,execInstWithSvc,execStr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
      AddrMode.baseReg,MemWidth.bytes,Memory.writeSized]
    intro denied
    exact Bool.noConfusion (lo.symm.trans denied)
  rw [clear,event_cons,first,event_cons,put_word _ .xzr 28 56 hi]
  rfl

theorem flag_events (s : State) (challenge : Bool) :
    decodedEvents (testFlag challenge) s =
      [observation s.pc (s.pc+4) s.sp s.sp,
       observation (s.pc+4) (if s.readReg64 .x21 = (if challenge then 1 else 0)
         then s.pc+4+4 else s.pc+16) s.sp s.sp] := by
  have next : (runDecoded (testFlag challenge) s).pc =
      if s.readReg64 .x21 = (if challenge then 1 else 0) then s.pc+4+4 else s.pc+16 := by
    rw [flag_effect]
    dsimp only
    split_ifs <;> rfl
  have stack : (runDecoded (testFlag challenge) s).sp = s.sp := by
    rw [flag_effect]
    dsimp only
    split_ifs <;> rfl
  change [observation s.pc (s.pc+4) s.sp s.sp,
    observation (s.pc+4) (runDecoded (testFlag challenge) s).pc s.sp
      (runDecoded (testFlag challenge) s).sp] = _
  rw [next,stack]

theorem status_events (l : LinkLayout) (s : State) (base : Word) (pc : s.pc = base + 140) :
    decodedEvents (block l .status) s =
      [observation s.pc (base + if s.readReg64 .x0 = 0#64 then 144 else 216) s.sp s.sp] := by
  have h := status_check l s base pc
  change [observation s.pc (runDecoded (block l .status) s).pc s.sp (runDecoded (block l .status) s).sp] = _
  rw [h]
  rfl

end Discv5.OnDatagram.ARM64
