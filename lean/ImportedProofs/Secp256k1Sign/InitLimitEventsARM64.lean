import ImportedProofs.Secp256k1Sign.InitEventsARM64

namespace Discv5.Init.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append frameEnterEvents frameReturnEvents
  save_code_events restore_code_events saveCode enteredState enter_code)
open Crypto.X25519.Mul.ARM64 (mov)
open Crypto.P256.ModPow.ARM64 (address)
open Discv5.Baseline (Address)
open Discv5.RecordBuild.ARM64 (observation read_word)
open Discv5.RecordChange.ARM64 (linear event_cons)
open Discv5.IDVerify.ARM64 (move_effect address_effect run_cons)

set_option maxRecDepth 41000
set_option maxHeartbeats 3500000

def setupData (q p : Address) : List (List DataAccess) :=
  [[⟨false,q+32,8⟩],[⟨true,p+104,8⟩],[⟨false,q+112,8⟩,⟨false,q+112+8,8⟩],[⟨true,p+2056,8⟩],[⟨true,p+2064,8⟩] ]

def subnetsData (q p : Address) : List (List DataAccess) :=
  [[⟨false,q+128,8⟩,⟨false,q+128+8,8⟩],[],[],[],[⟨true,p+2072,8⟩],[],[],[],[⟨true,p+2080,8⟩] ]

def lanData (q p : Address) : List (List DataAccess) :=
  [[⟨false,q+144,8⟩],[],[],[⟨true,p+2088,8⟩],[],[] ]

private theorem load (s : State) (off v : Address)
    (h : s.mem.read64 (s.readReg64 .x19 + off) = v)
    (r : s.mem.canRead (s.readReg64 .x19 + off) 8 = true) :
    runDecoded [.ldr .W64 .X64 false .x9 (.Offset .x19 off)] s =
      (s.writeReg64 .x9 v).advancePC := by
  rw [← h]; exact read_word s 9 19 off (by decide) r

private theorem pair (s : State) (r : BitVec 5) (off u v : Address)
    (f : s.mem.read64 (s.readReg64 .x19 + off) = u)
    (g : s.mem.read64 (s.readReg64 .x19 + (off + 8#64)) = v)
    (a : s.mem.canRead (s.readReg64 .x19 + off) 8 = true)
    (b : s.mem.canRead (s.readReg64 .x19 + (off + 8#64)) 8 = true) :
    runDecoded [.ldp .W64 false .x9 (.gpr r) (.Offset .x19 off)] s =
      ((s.writeReg64 .x9 u).writeReg64 (.gpr r) v).advancePC := by
  rw [← f,← g]; exact pair_load s r off a b


private theorem event_two (a b : Instr) (ops : List Instr) (s : State) :
    decodedEvents (a :: b :: ops) s =
      decodedEvents [a,b] s ++ decodedEvents ops (runDecoded [a,b] s) :=
  decodedEvents_append [a,b] ops s

theorem setup_events (s : State) {c : Config}
    (h : LimitInput s.mem (s.readReg64 .x19) (s.readReg64 .x20) c)
    (rights : Access s.mem (s.readReg64 .x19) (s.readReg64 .x20)) :
    decodedEvents setup s = linear s.pc s.sp (setupData (s.readReg64 .x19) (s.readReg64 .x20)) := by
  let p := s.readReg64 .x20
  have a := rights.store (p+104) c.seq.toBitVec
  rw [setup,event_cons,load _ 32 _ h.config.loaded.seq (rights.read 32 (by decide)),
    event_cons,store_word _ .x9 104 (by exact rights.write 104 (by decide)),
    event_cons,pair _ 10#5 112 c.bucketLimit.toBitVec c.tableLimit.toBitVec (by exact h.afterSeq.config.loaded.bucketLimit)
      (by exact h.afterSeq.config.loaded.tableLimit) (by exact a.read 112 (by decide))
      (by exact a.read 120 (by decide)),
    event_cons,store_word _ .x9 2056 (by
      simp [State.advancePC,State.setMem,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,canWrite_write64]
      exact rights.write 2056 (by decide)),
    event_cons,store_word _ .x10 2064 (by
      simp [State.advancePC,State.setMem,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,canWrite_write64]
      exact rights.write 2064 (by decide))]
  rfl

private theorem compare_events (s : State) (r : BitVec 5) :
    decodedEvents [.addSubShift .W64 .SUBS .xzr (.gpr r) .x10 .LSL 0,
      .condSelect .W64 .CSEL (.gpr r) (.gpr r) .x10 .LS] s = linear s.pc s.sp [[],[]] := by
  change [observation s.pc (s.pc+4) s.sp s.sp,
    observation (s.pc+4) (runDecoded [.addSubShift .W64 .SUBS .xzr (.gpr r) .x10 .LSL 0,
      .condSelect .W64 .CSEL (.gpr r) (.gpr r) .x10 .LS] s).pc s.sp
      (runDecoded [.addSubShift .W64 .SUBS .xzr (.gpr r) .x10 .LSL 0,
      .condSelect .W64 .CSEL (.gpr r) (.gpr r) .x10 .LS] s).sp] = _
  rw [compare_select s r]
  rfl

private theorem flag_events (s : State) :
    decodedEvents [.addSubImm .W64 .SUBS .xzr .x9 0 false,
      .condSelect .W64 .CSINC .x9 .xzr .xzr .EQ] s = linear s.pc s.sp [[],[]] := rfl

theorem subnets_events (s : State) {c : Config}
    (h : LimitInput s.mem (s.readReg64 .x19) (s.readReg64 .x20) c)
    (rights : Access s.mem (s.readReg64 .x19) (s.readReg64 .x20)) :
    decodedEvents subnets s = linear s.pc s.sp (subnetsData (s.readReg64 .x19) (s.readReg64 .x20)) := by
  have m4 (t : State) : runDecoded [.moveWide .W64 .MOVZ .x10 32 0] t =
      (t.writeReg64 .x10 32).advancePC := rfl
  have m6 (t : State) : runDecoded [.moveWide .W64 .MOVZ .x10 128 0] t =
      (t.writeReg64 .x10 128).advancePC := rfl
  rw [subnets,event_cons,pair _ 11#5 128 c.subnet4.toBitVec c.subnet6.toBitVec (by exact h.config.loaded.subnet4)
      (by exact h.config.loaded.subnet6) (by exact rights.read 128 (by decide))
      (by exact rights.read 136 (by decide)),
    event_cons,m4,event_two,compare_events _ 9#5,compare_select _ 9#5,
    event_cons,store_word _ .x9 2072 (by exact rights.write 2072 (by decide)),
    event_cons,m6,event_two,compare_events _ 11#5,compare_select _ 11#5,
    event_cons,store_word _ .x11 2080 (by
      simp [State.advancePC,State.setPState,State.setMem,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,canWrite_write64]
      exact rights.write 2080 (by decide))]
  rfl

theorem lan_events (s : State) {c : Config}
    (h : LimitInput s.mem (s.readReg64 .x19) (s.readReg64 .x20) c)
    (rights : Access s.mem (s.readReg64 .x19) (s.readReg64 .x20)) :
    decodedEvents lan s = linear s.pc s.sp (lanData (s.readReg64 .x19) (s.readReg64 .x20)) := by
  rw [lan,event_cons,load _ 144 c.limitLan.toBitVec (by exact h.config.loaded.limitLan) (by exact rights.read 144 (by decide)),
    event_two,flag_events,compare_flag,event_cons,store_word _ .x9 2088 (by exact rights.write 2088 (by decide)),
    event_cons,move_effect,event_cons,address_effect]
  rfl

end Discv5.Init.ARM64
