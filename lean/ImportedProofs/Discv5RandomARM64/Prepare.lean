import ImportedProofs.Discv5RandomARM64.Stages

namespace Discv5.Random.ARM64
open Arm64 Crypto.ARM64.Imported
open Discv5.Reseed.ARM64 (Word writeHeaderField copyPair)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def advanceCounterCode : List Instr :=
  [.ldr .W64 .X64 false .x9 (.Offset .x19 144#64),
   .str .X64 .x9 (.Offset .sp 56#64),
   .addSubImm .W64 .ADD .x9 .x9 1#12 false,
   .str .X64 .x9 (.Offset .x19 144#64)]

def shaArgumentsCode : List Instr :=
  [.addSubImm .W64 .ADD .x0 .sp 0#12 false, .addSubImm .W64 .ADD .x1 .sp 64#12 false]

def prepareCode : List Instr :=
  writeHeaderField 64 0 ++ writeHeaderField 24 8 ++ writeHeaderField 40 16 ++
    copyPair 19 112 24 ++ copyPair 19 128 40 ++ advanceCounterCode ++ shaArgumentsCode

theorem prepare_decode (calls : BranchWords) : (prepare calls).mapM decode = some prepareCode := rfl

def counterAddress (s : State) : Word := s.readReg64 .x19 + 144#64

def privateCounter (s : State) : Word := s.sp + 56#64

def counterUpdate (s : State) : State :=
  let old := s.mem.read64 (counterAddress s)
  ((s.writeReg64 .x9 (old + 1#64)).setPC (s.pc + 16#64)).setMem
    ((s.mem.write64 (privateCounter s) old).write64 (counterAddress s) (old + 1#64))

theorem counter_runs (s : State) (aligned : s.spAligned = true)
    (read : s.mem.canRead (counterAddress s) 8 = true)
    (stash : s.mem.canWrite (privateCounter s) 8 = true)
    (update : (s.mem.write64 (privateCounter s) (s.mem.read64 (counterAddress s))).canWrite
      (counterAddress s) 8 = true) :
    runDecoded advanceCounterCode s = counterUpdate s := by
  simp (config := {decide := true}) [counterAddress, privateCounter, State.readReg64, RegFile.read] at read stash update
  simp only [State.spAligned, beq_iff_eq] at aligned
  simp (config := {decide := true}) [advanceCounterCode, runDecoded, execInstWithSvc, execLdr,
    execStr, execAddSubImm, evalAddSub, addWithCarry64_add, State.readReg, State.writeReg,
    checkAddrSPAligned, checkRegSPAligned, State.spAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Memory.readSized, Memory.writeSized, privateCounter, counterAddress, counterUpdate, aligned,
    read, stash, update, State.setMem, State.advancePC, State.setPC, State.writeReg64, State.readReg64,
    RegFile.write, RegFile.read, BitVec.add_assoc]
  funext i
  by_cases equal : i = 9#5 <;> simp [equal]

def shaArguments (s : State) : State :=
  ((s.writeReg64 .x0 s.sp).writeReg64 .x1 (s.sp + 64#64)).setPC (s.pc + 8#64)

theorem sha_arguments_run (s : State) :
    runDecoded shaArgumentsCode s = shaArguments s := by
  simp (config := {decide := true}) [shaArgumentsCode, runDecoded, execInstWithSvc, execAddSubImm,
    evalAddSub, addWithCarry64_add, State.readReg, State.writeReg, State.advancePC,
    State.setPC, State.writeReg64, shaArguments, BitVec.add_assoc]

end Discv5.Random.ARM64
