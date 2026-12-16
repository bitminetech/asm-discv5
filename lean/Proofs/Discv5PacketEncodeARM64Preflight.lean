import Proofs.Discv5PacketEncodeARM64Sizing

namespace Discv5.PacketEncode.ARM64
open Arm64

set_option maxRecDepth 36000
set_option maxHeartbeats 3500000

variable {base : Addr} {p : Children} {calls : CallWords} {s : State}

def preflightSite (flag n message cap : Addr) : Site :=
  landing 148 148 (fun _ _ => 43) flag n message cap

def preflightState (base : Addr) (s : State) (n message cap : Addr) :=
  let t := authState base s n
  match authWord (s.readReg64 (.gpr 24)) n with
  | none => t
  | some _ => sizingState base t message cap

def preflightTrace (base : Addr) (s : State) (n message cap : Addr) :=
  let first := authTrace base s n
  match authWord (s.readReg64 (.gpr 24)) n with
  | none => first
  | some _ => first ++ sizingTrace base (authState base s n) message cap

structure Preflight (s : State) (n message cap : Addr) : Prop where
  initial : s.readReg64 (.gpr 9) = 32#64
  invalid : s.readReg64 .x0 = 6#64
  readCount : s.readReg64 (.gpr 24) = 2#64 → s.mem.canRead (s.readReg64 (.gpr 19)+216#64) 8 = true
  loadCount : s.readReg64 (.gpr 24) = 2#64 → s.mem.read64 (s.readReg64 (.gpr 19)+216#64) = n
  readMsg : s.readReg64 (.gpr 24) ≠ 1#64 → s.mem.canRead (s.readReg64 (.gpr 22)+16#64) 8 = true
  loadMsg : s.readReg64 (.gpr 24) ≠ 1#64 → s.mem.read64 (s.readReg64 (.gpr 22)+16#64) = message
  readCap : s.mem.canRead (s.readReg64 (.gpr 23)) 8 = true
  loadCap : s.mem.read64 (s.readReg64 (.gpr 23)) = cap

theorem preflight_path (rel : Relocations base p calls) (start : Cursor base calls 16 s)
    {n message cap : Addr} (data : Preflight s n message cap) :
    Path base calls s (preflightTrace base s n message cap) (preflightState base s n message cap) ∧
    Cursor base calls (preflightSite (s.readReg64 (.gpr 24)) n message cap) (preflightState base s n message cap) := by
  let t := authState base s n
  obtain ⟨first,cursor⟩ := auth_path rel start data.readCount data.loadCount
  cases accepted : authWord (s.readReg64 (.gpr 24)) n with
  | none =>
    simp only [preflightTrace,preflightState,preflightSite,landing,accepted] at cursor ⊢
    exact ⟨first,cursor⟩
  | some len =>
    rw [accepted] at cursor
    have ready : Cursor base calls 27 t := cursor
    have size : t.readReg64 (.gpr 9) = len := auth_value base s n data.initial accepted
    obtain ⟨mem,_,_,_,_,_,msg,out,code⟩ := auth_preserves base s n
    have rm : t.readReg64 (.gpr 24) ≠ 1#64 → t.mem.canRead (t.readReg64 (.gpr 22)+16#64) 8 = true := by
      unfold t; rw [code,mem,msg]; exact data.readMsg
    have lm : t.readReg64 (.gpr 24) ≠ 1#64 → t.mem.read64 (t.readReg64 (.gpr 22)+16#64) = message := by
      unfold t; rw [code,mem,msg]; exact data.loadMsg
    have rc : t.mem.canRead (t.readReg64 (.gpr 23)) 8 = true := by
      unfold t; rw [mem,out]; exact data.readCap
    have lc : t.mem.read64 (t.readReg64 (.gpr 23)) = cap := by
      unfold t; rw [mem,out]; exact data.loadCap
    obtain ⟨body,last⟩ := sizing_path rel ready rm lm rc lc
    have eq : bytesNeeded t message = wireTotal (s.readReg64 (.gpr 24)) (len+39#64) message := by
      unfold bytesNeeded headerSize
      rw [size,show t.readReg64 (.gpr 24) = s.readReg64 (.gpr 24) from code]
    rw [eq] at last
    simp only [preflightTrace,preflightState,preflightSite,landing,accepted]
    exact ⟨first.append body,last⟩

end Discv5.PacketEncode.ARM64
