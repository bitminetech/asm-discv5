import ImportedProofs.Secp256k1Sign.StepRouteDataARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Zero.ARM64 (Within)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : State}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.HMACSHA256.ARM64 (decodedEvents)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}



private theorem store_preserves (s : State) (d r : Reg) (off : Word) (a : Reg) :
    (execInstWithSvc noSyscalls (.str .X64 d (.Offset r off)) s).readReg64 a = s.readReg64 a := by
  simp only [execInstWithSvc,execStr]
  split_ifs <;> rfl

def queueRows (output events : Word) : ReadRows :=
  [[],[⟨true,output+8,8⟩],[⟨true,output+16,8⟩],[⟨false,events+8,8⟩],[]]

theorem queue_data (s : State) :
    cursorData queueCode s = queueRows (s.readReg64 (.gpr 23)) (s.readReg64 .x21) := by
  simp only [queueCode,rangeCode,List.take_succ_cons,List.take_zero,List.cons_append,List.nil_append,
    cursorData,dataAccesses,evalAddrMode,store_preserves,queueRows]
  rfl

def storeRows (root work : Word) : ReadRows :=
  [[⟨true,root+152,8⟩],[⟨true,work+24,8⟩],[⟨true,work+8,8⟩],[⟨true,work+16,8⟩],[],[]]

theorem store_data (s : State) :
    cursorData clockStores s = storeRows (s.readReg64 .x19) (s.readReg64 (.gpr 22)) := by
  simp only [clockStores,cursorData,dataAccesses,evalAddrMode,store_preserves,storeRows]
  rfl

def timeRows (tick root : Word) : ReadRows :=
  [[⟨false,tick+0,8⟩],[⟨false,root+152,8⟩],[],[]]

theorem time_data (s : State) :
    cursorData clockTest s = timeRows (s.readReg64 .x20) (s.readReg64 .x19) := by
  have same : (execInstWithSvc noSyscalls (.ldr .W64 .X64 false .x9 (.Offset .x20 0)) s).readReg64 .x19 =
      s.readReg64 .x19 := by
    simp only [execInstWithSvc,execLdr]
    split_ifs <;> rfl
  simp only [clockTest,cursorData,dataAccesses,evalAddrMode,same,timeRows]

end Discv5.Step.ARM64
