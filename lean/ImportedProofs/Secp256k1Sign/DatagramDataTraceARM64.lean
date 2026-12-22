import ImportedProofs.Secp256k1Sign.DatagramTraceARM64
import ImportedProofs.Secp256k1Sign.DatagramFragmentARM64

namespace Discv5.OnDatagram.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Discv5.RecordBuild.ARM64 (observation read_word)
open Discv5.RecordChange.ARM64 (event_cons linear leave_events)
open Discv5.IDVerify.ARM64 (move_effect address_effect run_cons)
open private imm from ImportedProofs.Secp256k1Sign.DatagramOpenARM64

set_option maxHeartbeats 5200000
set_option maxRecDepth 50000

theorem packet_events (s : State) (ok : PacketAccess s) :
    decodedEvents packetArgs s =
      linear s.pc s.sp [[],[],[⟨false,eventLen s,8⟩],[⟨true,incoming s+8080+16,8⟩],
        [],[⟨true,incoming s+8080+0,8⟩],[],[⟨true,incoming s+8080+8,8⟩],
        [],[],[⟨false,eventLen s,8⟩]] := by
  rw [packetArgs,event_cons,imm,event_cons,add_offset,
    event_cons,read_word _ 9 19 48 (by decide) (by exact ok.count),
    event_cons,put_word _ .x9 20 16 (by
      simpa (config := {decide := true}) [State.advancePC,State.readReg64,State.writeReg64,
        RegFile.read,RegFile.write,BitVec.add_assoc,incoming] using ok.first),
    event_cons,imm,event_cons,put_word _ (.gpr 17) 20 0 (by
      simpa (config := {decide := true}) [State.advancePC,State.readReg64,State.writeReg64,
        State.setMem,RegFile.read,RegFile.write,BitVec.add_assoc,incoming,countMem,eventLen] using ok.second),
    event_cons,imm,event_cons,put_word _ (.gpr 17) 20 8 (by
      simpa (config := {decide := true}) [State.advancePC,State.readReg64,State.writeReg64,
        State.setMem,RegFile.read,RegFile.write,BitVec.add_assoc,incoming,countMem,eventLen,sizeMem] using ok.third),
    event_cons,address_effect,event_cons,address_effect,event_cons,read_word _ 2 19 48 (by decide) (by
      simpa (config := {decide := true}) [State.advancePC,State.readReg64,State.writeReg64,
        State.setMem,RegFile.read,RegFile.write,BitVec.add_assoc,incoming,countMem,eventLen,sizeMem,offsetMem] using ok.last)]
  rfl

theorem decode_events (s : State) (ok : s.mem.canRead (incoming s + 8) 8 = true) :
    decodedEvents decodeArgs s =
      linear s.pc s.sp [[],[⟨false,incoming s+8,8⟩],[],[]] := by
  rw [decodeArgs,event_cons,move_effect,event_cons,read_word _ 9 28 8 (by decide) (by exact ok),
    event_cons,address_effect,event_cons,address_effect]
  rfl

theorem reset_events (s : State) (ok : MessageAccess s) :
    decodedEvents resetArgs s =
      linear s.pc s.sp [[],[],[⟨true,incoming s+5472+16,8⟩],
        [],[⟨true,incoming s+5472+0,8⟩],[],[⟨true,incoming s+5472+8,8⟩],
        [⟨false,incoming s+168,8⟩],[]] := by
  rw [resetArgs,event_cons,imm,event_cons,add_offset,event_cons,put_word _ .xzr 9 16 (by
      simpa (config := {decide := true}) [State.advancePC,State.readReg64,State.writeReg64,
        RegFile.read,RegFile.write,BitVec.add_assoc,incoming] using ok.count),
    event_cons,imm,event_cons,put_word _ (.gpr 17) 9 0 (by
      simpa (config := {decide := true}) [State.advancePC,State.readReg64,State.writeReg64,
        State.setMem,RegFile.read,RegFile.write,BitVec.add_assoc,incoming] using ok.size),
    event_cons,imm,event_cons,put_word _ (.gpr 17) 9 8 (by
      simpa (config := {decide := true}) [State.advancePC,State.readReg64,State.writeReg64,
        State.setMem,RegFile.read,RegFile.write,BitVec.add_assoc,incoming] using ok.offset),
    event_cons,read_word _ 21 28 168 (by decide) (by
      simpa (config := {decide := true}) [State.advancePC,State.readReg64,State.writeReg64,
        State.setMem,RegFile.read,RegFile.write,BitVec.add_assoc,incoming,emptyMessage] using ok.flag),
    event_cons,move_effect]
  rfl

end Discv5.OnDatagram.ARM64
